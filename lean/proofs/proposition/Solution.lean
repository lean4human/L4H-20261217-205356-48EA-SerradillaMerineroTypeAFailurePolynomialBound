import Target

/-- A finite gap set represents an additive submonoid of the natural numbers
whose complement is finite. -/
def SerradillaTypeA.IsGapSet (gaps : Finset ℕ) : Prop :=
  0 ∉ gaps ∧ ∀ s t, s ∉ gaps → t ∉ gaps → s + t ∉ gaps

/-- A type A obstruction has its kth largest gap doubled to another gap. -/
def SerradillaTypeA.TypeAFailure (k : ℕ) (gaps : Finset ℕ) : Prop :=
  ∃ f ∈ gaps, (gaps.filter (f < ·)).card = k - 1 ∧ 2 * f ∈ gaps

private def SerradillaTypeA.frobenius (gaps : Finset ℕ) : ℕ := gaps.sup id

private def SerradillaTypeA.lowInterval (F : ℕ) : Finset ℕ := Finset.Icc 1 (F / 2)
private def SerradillaTypeA.highGaps (F : ℕ) (gaps : Finset ℕ) : Finset ℕ :=
  gaps.filter (F / 2 < ·)

private def SerradillaTypeA.exceptions (gaps : Finset ℕ) : Finset ℕ :=
  (SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) \ gaps) ∪ SerradillaTypeA.highGaps (SerradillaTypeA.frobenius gaps) gaps

private theorem SerradillaTypeA.mem_le_frobenius {gaps : Finset ℕ} {n : ℕ} (hn : n ∈ gaps) :
    n ≤ SerradillaTypeA.frobenius gaps := Finset.le_sup (f := id) hn

private theorem SerradillaTypeA.gaps_from_exceptions {gaps : Finset ℕ} (hZero : 0 ∉ gaps) :
    gaps = (SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) \ SerradillaTypeA.exceptions gaps) ∪
      (SerradillaTypeA.exceptions gaps \ SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps)) := by
  ext x
  by_cases hx : x = 0
  · subst x
    simp [hZero, SerradillaTypeA.exceptions, SerradillaTypeA.lowInterval, SerradillaTypeA.highGaps]
  by_cases hHalf : x ≤ SerradillaTypeA.frobenius gaps / 2
  · have hMem : x ∈ SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) := by
      simp [SerradillaTypeA.lowInterval, Nat.one_le_iff_ne_zero, hx, hHalf]
    simp [SerradillaTypeA.exceptions, SerradillaTypeA.highGaps, hMem, not_lt_of_ge hHalf]
  · have hMem : x ∉ SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) := by
      simp [SerradillaTypeA.lowInterval, hHalf]
    simp [SerradillaTypeA.exceptions, SerradillaTypeA.highGaps, hMem, Nat.lt_of_not_ge hHalf]

private def SerradillaTypeA.smallSubsets (U : Finset ℕ) (r : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (r + 1)).biUnion (fun i => U.powersetCard i)

private def SerradillaTypeA.otherHighGaps (gaps : Finset ℕ) : Finset ℕ :=
  (SerradillaTypeA.highGaps (SerradillaTypeA.frobenius gaps) gaps).erase (SerradillaTypeA.frobenius gaps)

private def SerradillaTypeA.reflectedNongaps (gaps : Finset ℕ) : Finset ℕ :=
  (SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) \ gaps).image (fun a => SerradillaTypeA.frobenius gaps - a)

private theorem SerradillaTypeA.reflectedNongaps_subset {gaps : Finset ℕ}
    (hGap : SerradillaTypeA.IsGapSet gaps) (hF : SerradillaTypeA.frobenius gaps ∈ gaps) :
    SerradillaTypeA.reflectedNongaps gaps ⊆ SerradillaTypeA.otherHighGaps gaps := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  simp only [SerradillaTypeA.lowInterval, Finset.mem_sdiff, Finset.mem_Icc] at ha
  have hReflect : SerradillaTypeA.frobenius gaps - a ∈ gaps := by
    by_contra hMissing
    have hSum := hGap.2 a (SerradillaTypeA.frobenius gaps - a) ha.2 hMissing
    exact hSum (by rwa [Nat.add_sub_of_le (by omega)])
  simp only [SerradillaTypeA.otherHighGaps, SerradillaTypeA.highGaps, Finset.mem_erase, Finset.mem_filter]
  refine ⟨by omega, hReflect, ?_⟩
  by_contra! h
  have he : SerradillaTypeA.frobenius gaps - a = a := by omega
  exact ha.2 (he ▸ hReflect)

private theorem SerradillaTypeA.typeAFailure_highGaps {gaps : Finset ℕ} {k : ℕ}
    (hGap : SerradillaTypeA.IsGapSet gaps) (hType : SerradillaTypeA.TypeAFailure k gaps) :
    SerradillaTypeA.frobenius gaps ∈ SerradillaTypeA.highGaps (SerradillaTypeA.frobenius gaps) gaps ∧
      (SerradillaTypeA.highGaps (SerradillaTypeA.frobenius gaps) gaps).card ≤ k - 1 := by
  obtain ⟨f, hf, hRank, hDouble⟩ := hType
  have hF : SerradillaTypeA.frobenius gaps ∈ gaps := by
    obtain ⟨a, ha, hMax⟩ := Finset.exists_mem_eq_sup gaps ⟨f, hf⟩ id
    change SerradillaTypeA.frobenius gaps = a at hMax
    rwa [hMax]
  have hPos : 0 < f := Nat.pos_of_ne_zero (fun h => hGap.1 (h ▸ hf))
  have hDoubleLe : 2 * f ≤ SerradillaTypeA.frobenius gaps := SerradillaTypeA.mem_le_frobenius hDouble
  refine ⟨Finset.mem_filter.mpr ⟨hF, by omega⟩, ?_⟩
  rw [← hRank]
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, haHigh⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, by omega⟩

private theorem SerradillaTypeA.recover_lowNongaps (gaps : Finset ℕ) :
    (SerradillaTypeA.reflectedNongaps gaps).image (fun a => SerradillaTypeA.frobenius gaps - a) =
      SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) \ gaps := by
  rw [SerradillaTypeA.reflectedNongaps, Finset.image_image]
  refine Finset.image_congr ?_ |>.trans Finset.image_id
  intro a ha
  change a ∈ SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius gaps) \ gaps at ha
  have hHalf := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
  simp only [Function.comp_apply, id_eq]
  omega

private theorem SerradillaTypeA.frobenius_lt_twice_genus {gaps : Finset ℕ} (hGap : SerradillaTypeA.IsGapSet gaps)
    (hF : SerradillaTypeA.frobenius gaps ∈ gaps) : SerradillaTypeA.frobenius gaps < 2 * gaps.card := by
  let F := SerradillaTypeA.frobenius gaps
  let interval := Finset.range (F + 1)
  have gapInInterval : gaps ⊆ interval := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (SerradillaTypeA.mem_le_frobenius hn))
  have codomainCard := Finset.card_le_card_of_injOn (fun a => F - a)
    (s := interval \ gaps) (t := gaps) (by
      intro a ha
      have hInterval := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
      by_contra missing
      have closed := hGap.2 a (F - a) (Finset.mem_sdiff.mp ha).2 missing
      exact closed (by rwa [Nat.add_sub_of_le (by omega)])) (by
      intro a ha b hb he
      have ha' := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_sdiff.mp hb).1
      change F - a = F - b at he
      omega)
  have hCard := Finset.card_sdiff_add_card_eq_card gapInInterval
  rw [show interval.card = F + 1 by simp [interval]] at hCard
  omega

private noncomputable def SerradillaTypeA.encode (gaps : Finset ℕ) :
    ℕ × (Σ _ : ℕ, Σ _ : Finset ℕ, Finset ℕ) :=
  (SerradillaTypeA.frobenius gaps, ⟨(SerradillaTypeA.otherHighGaps gaps).card, SerradillaTypeA.otherHighGaps gaps, SerradillaTypeA.reflectedNongaps gaps⟩)

private theorem SerradillaTypeA.encode_injective {a b : Finset ℕ}
    (ha : SerradillaTypeA.IsGapSet a) (hb : SerradillaTypeA.IsGapSet b)
    (haF : SerradillaTypeA.frobenius a ∈ SerradillaTypeA.highGaps (SerradillaTypeA.frobenius a) a)
    (hbF : SerradillaTypeA.frobenius b ∈ SerradillaTypeA.highGaps (SerradillaTypeA.frobenius b) b)
    (h : SerradillaTypeA.encode a = SerradillaTypeA.encode b) : a = b := by
  have hF : SerradillaTypeA.frobenius a = SerradillaTypeA.frobenius b := congrArg Prod.fst h
  have hOther : SerradillaTypeA.otherHighGaps a = SerradillaTypeA.otherHighGaps b :=
    congrArg (fun z : ℕ × (Σ _ : ℕ, Σ _ : Finset ℕ, Finset ℕ) => z.2.2.1) h
  have hReflected : SerradillaTypeA.reflectedNongaps a = SerradillaTypeA.reflectedNongaps b :=
    congrArg (fun z : ℕ × (Σ _ : ℕ, Σ _ : Finset ℕ, Finset ℕ) => z.2.2.2) h
  have hHigh : SerradillaTypeA.highGaps (SerradillaTypeA.frobenius a) a = SerradillaTypeA.highGaps (SerradillaTypeA.frobenius b) b := by
    rw [← Finset.insert_erase haF, ← Finset.insert_erase hbF]
    change insert (SerradillaTypeA.frobenius a) (SerradillaTypeA.otherHighGaps a) = insert (SerradillaTypeA.frobenius b) (SerradillaTypeA.otherHighGaps b)
    rw [hF, hOther]
  have hLow : SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius a) \ a = SerradillaTypeA.lowInterval (SerradillaTypeA.frobenius b) \ b := by
    rw [← SerradillaTypeA.recover_lowNongaps a, ← SerradillaTypeA.recover_lowNongaps b, hF, hReflected]
  have hEx : SerradillaTypeA.exceptions a = SerradillaTypeA.exceptions b := by
    unfold SerradillaTypeA.exceptions
    rw [hLow, hHigh]
  calc
    a = _ := SerradillaTypeA.gaps_from_exceptions ha.1
    _ = _ := by rw [hF, hEx]
    _ = b := (SerradillaTypeA.gaps_from_exceptions hb.1).symm

private noncomputable def SerradillaTypeA.codes (g k : ℕ) :
    Finset (ℕ × (Σ _ : ℕ, Σ _ : Finset ℕ, Finset ℕ)) :=
  (Finset.range (2 * g)) ×ˢ (Finset.range (k - 1)).sigma
    (fun j => ((Finset.range (2 * g)).powersetCard j).sigma (fun H => H.powerset))

private theorem SerradillaTypeA.code_mem {g k : ℕ} {G : Finset ℕ} (hCard : G.card = g) (hk : 4 ≤ k)
    (hGap : SerradillaTypeA.IsGapSet G) (hType : SerradillaTypeA.TypeAFailure k G) :
    SerradillaTypeA.encode G ∈ SerradillaTypeA.codes g k := by
  obtain ⟨hF, hSmall⟩ := SerradillaTypeA.typeAFailure_highGaps hGap hType
  have hBound := SerradillaTypeA.frobenius_lt_twice_genus hGap (Finset.mem_filter.mp hF).1
  rw [hCard] at hBound
  have hOther : (SerradillaTypeA.otherHighGaps G).card < k - 1 := by
    rw [SerradillaTypeA.otherHighGaps, Finset.card_erase_of_mem hF]
    omega
  have hSub : SerradillaTypeA.otherHighGaps G ⊆ Finset.range (2 * g) := by
    intro n hn
    have hGapN := (Finset.mem_filter.mp (Finset.mem_erase.mp hn).2).1
    exact Finset.mem_range.mpr ((SerradillaTypeA.mem_le_frobenius hGapN).trans_lt hBound)
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hBound,
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hOther, Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hSub, rfl⟩,
        Finset.mem_powerset.mpr (SerradillaTypeA.reflectedNongaps_subset hGap (Finset.mem_filter.mp hF).1)⟩⟩⟩

private theorem SerradillaTypeA.card_codes (g k : ℕ) :
    (SerradillaTypeA.codes g k).card = (2 * g) *
      Finset.sum (Finset.range (k - 1)) (fun j => (2 * g).choose j * 2 ^ j) := by
  rw [SerradillaTypeA.codes, Finset.card_product, Finset.card_range, Finset.card_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.card_sigma]
  calc
    _ = ∑ _H ∈ (Finset.range (2 * g)).powersetCard j, 2 ^ j := by
      apply Finset.sum_congr rfl
      intro H hH
      rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hH).2]
    _ = _ := by simp [Finset.card_powersetCard]

private noncomputable def SerradillaTypeA.gapFinset (S : AddSubmonoid ℕ) : Finset ℕ := by
  classical
  exact if h : (serradillaGaps S).Finite then h.toFinset else ∅

private theorem SerradillaTypeA.gapFinset_properties {g k : ℕ} {S : AddSubmonoid ℕ}
    (h : serradillaFailAEligible g k S) :
    (SerradillaTypeA.gapFinset S).card = g ∧ SerradillaTypeA.IsGapSet (SerradillaTypeA.gapFinset S) ∧ SerradillaTypeA.TypeAFailure k (SerradillaTypeA.gapFinset S) := by
  classical
  obtain ⟨⟨finite, genus⟩, _domain, f, hkth, doubled⟩ := h
  have gap_eq : SerradillaTypeA.gapFinset S = finite.toFinset := by simp [SerradillaTypeA.gapFinset, finite]
  have present (n : ℕ) : n ∈ SerradillaTypeA.gapFinset S ↔ n ∉ S := by
    rw [gap_eq, Set.Finite.mem_toFinset]
    rfl
  refine ⟨?_, ⟨?_, ?_⟩, f, (present _).mpr hkth.1, ?_, (present _).mpr doubled.2⟩
  · rw [gap_eq, ← Set.ncard_eq_toFinset_card _ finite]
    exact genus
  · simp [present]
  · intro n m hn hm
    rw [present, not_not] at hn hm ⊢
    exact S.add_mem hn hm
  · have eql : ↑((SerradillaTypeA.gapFinset S).filter (f < ·)) = serradillaLargerGaps S f := by
      ext n
      simp [serradillaLargerGaps, serradillaGaps, present, and_comm]
    have hK := hkth.2
    rw [← eql, Set.ncard_coe_finset] at hK
    omega

theorem SerradillaTypeA.count_bound : wishpool_target_prop := by
  intro k hk g
  classical
  let family := {S : AddSubmonoid ℕ | serradillaFailAEligible g k S}
  change family.ncard ≤ _
  rw [← SerradillaTypeA.card_codes, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun S => SerradillaTypeA.encode (SerradillaTypeA.gapFinset S))
  · intro S h
    obtain ⟨c, a, t⟩ := SerradillaTypeA.gapFinset_properties h
    exact SerradillaTypeA.code_mem c hk a t
  · intro A hA B hB he
    obtain ⟨_, aA, tA⟩ := SerradillaTypeA.gapFinset_properties hA
    obtain ⟨_, aB, tB⟩ := SerradillaTypeA.gapFinset_properties hB
    have hEq := SerradillaTypeA.encode_injective aA aB (SerradillaTypeA.typeAFailure_highGaps aA tA).1
      (SerradillaTypeA.typeAFailure_highGaps aB tB).1 he
    have hFa : (serradillaGaps A).Finite := hA.1.1
    have hFb : (serradillaGaps B).Finite := hB.1.1
    have eqA : SerradillaTypeA.gapFinset A = hFa.toFinset := by simp [SerradillaTypeA.gapFinset, hFa]
    have eqB : SerradillaTypeA.gapFinset B = hFb.toFinset := by simp [SerradillaTypeA.gapFinset, hFb]
    rw [eqA, eqB] at hEq
    ext n
    have hn := congrArg (n ∈ ·) hEq
    simp only [Set.Finite.mem_toFinset, serradillaGaps, Set.mem_ofPred_eq] at hn
    exact not_iff_not.mp (iff_of_eq hn)

theorem wishpool_solution : wishpool_target_prop := SerradillaTypeA.count_bound
