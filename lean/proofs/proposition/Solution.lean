import Target

private abbrev SerradillaFailACode :=
  ℕ × Sigma (fun _ : ℕ => Sigma (fun _ : Finset ℕ => Finset ℕ))

private def serradillaFailACodes (g k : ℕ) : Finset SerradillaFailACode :=
  (Finset.range (2 * g)).product
    ((Finset.range (k - 1)).sigma fun j =>
      ((Finset.range (2 * g)).powersetCard j).sigma fun H => H.powerset)

private theorem serradillaFailACodes_card (g k : ℕ) :
    (serradillaFailACodes g k).card =
      (2 * g) * Finset.sum (Finset.range (k - 1)) (fun j => (2 * g).choose j * 2 ^ j) := by
  have hfiber (j : ℕ) :
      (((Finset.range (2 * g)).powersetCard j).sigma fun H => H.powerset).card =
        (2 * g).choose j * 2 ^ j := by
    rw [Finset.card_sigma]
    calc
      _ = ((Finset.range (2 * g)).powersetCard j).card * 2 ^ j := by
        apply Finset.sum_const_nat
        intro H hH
        rw [Finset.card_powerset, (Finset.mem_powersetCard.mp hH).2]
      _ = _ := by rw [Finset.card_powersetCard, Finset.card_range]
  unfold serradillaFailACodes
  rw [Finset.product_eq_sprod, Finset.card_product, Finset.card_range, Finset.card_sigma]
  exact congrArg (fun n : ℕ => (2 * g) * n)
    (Finset.sum_congr rfl (fun j _ => hfiber j))

private def serradillaDecodeGaps (d : SerradillaFailACode) : Set ℕ :=
  {n | 0 < n ∧ n ≤ d.1 ∧
    if 2 * n ≤ d.1 then d.1 - n ∉ d.2.2.2 else n = d.1 ∨ n ∈ d.2.2.1}

private theorem serradillaFailACode_exists {g k : ℕ} {S : AddSubmonoid ℕ}
    (hS : serradillaFailAEligible g k S) :
    ∃ d ∈ serradillaFailACodes g k, serradillaDecodeGaps d = serradillaGaps S := by
  classical
  obtain ⟨⟨hfinite, hgenus⟩, _, f, ⟨hfgap, hrank⟩, hdouble⟩ := hS
  let G := hfinite.toFinset
  have hG (n : ℕ) : n ∈ G ↔ n ∉ S := hfinite.mem_toFinset
  have hGcard : G.card = g :=
    (Set.ncard_eq_toFinset_card _ hfinite).symm.trans hgenus
  let F := G.max' ⟨f, (hG f).2 hfgap⟩
  have hFgap : F ∉ S := (hG F).1 (Finset.max'_mem _ _)
  have hmax {n : ℕ} (hn : n ∉ S) : n ≤ F := Finset.le_max' G n ((hG n).2 hn)
  have hreflect {n : ℕ} (hle : n ≤ F) (hn : n ∈ S) : F - n ∉ S := by
    intro h
    exact hFgap (by simpa only [Nat.sub_add_cancel hle] using S.add_mem h hn)

  let U := Finset.range (F + 1)
  let members := U.filter (fun n => n ∈ S)
  have hGfilter : U.filter (fun n => n ∉ S) = G := by
    ext n
    rw [Finset.mem_filter, hG]
    exact ⟨And.right, fun hn => ⟨Finset.mem_range.mpr (by have := hmax hn; omega), hn⟩⟩
  have hpartition := Finset.card_filter_add_card_filter_not (s := U) (fun n => n ∈ S)
  change members.card + (U.filter fun n => n ∉ S).card = U.card at hpartition
  rw [hGfilter, hGcard] at hpartition
  have hUcard : U.card = F + 1 := Finset.card_range _
  rw [hUcard] at hpartition
  have hmember {n : ℕ} (hn : n ∈ members) : n ≤ F ∧ n ∈ S := by
    have hp := Finset.mem_filter.mp hn
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hp.1), hp.2⟩
  have hreflectionCard : members.card ≤ G.card := by
    refine Finset.card_le_card_of_injOn (fun n => F - n) ?_ ?_
    · intro n hn
      have hn' : n ∈ members := hn
      exact (hG _).2 (hreflect (hmember hn').1 (hmember hn').2)
    · intro a ha b hb hab
      have ha' : a ∈ members := ha
      have hb' : b ∈ members := hb
      have haF := (hmember ha').1
      have hbF := (hmember hb').1
      change F - a = F - b at hab
      omega
  have hFbound : F < 2 * g := by omega

  change f < 2 * f ∧ 2 * f ∉ S at hdouble
  have h2gap : 2 * f ∉ S := hdouble.2
  have hfbound : 2 * f ≤ F := hmax h2gap
  have hfF : f < F := by
    have hlt : f < 2 * f := hdouble.1
    omega
  have hfiniteLarger : (serradillaLargerGaps S f).Finite := by
    refine hfinite.subset ?_
    intro n hn
    change f < n ∧ n ∈ serradillaGaps S at hn
    exact hn.2
  let larger := hfiniteLarger.toFinset
  have hLarger (n : ℕ) : n ∈ larger ↔ f < n ∧ n ∉ S := hfiniteLarger.mem_toFinset
  have hLargerCard : larger.card + 1 = k := by
    rw [← Set.ncard_eq_toFinset_card _ hfiniteLarger]
    exact hrank
  have hFinLarger : F ∈ larger := (hLarger F).2 ⟨hfF, hFgap⟩

  let H := G.filter (fun n => F < 2 * n ∧ n < F)
  let B := H.filter (fun n => F - n ∈ S)
  have hH (n : ℕ) : n ∈ H ↔ n ∉ S ∧ F < 2 * n ∧ n < F := by
    change (n ∈ G.filter (fun i => F < 2 * i ∧ i < F)) ↔ _
    rw [Finset.mem_filter, hG]
  have hHcard : H.card < k - 1 := by
    have hsubset : H ⊆ larger.erase F := by
      intro n hn
      obtain ⟨hgap, hhalf, hlt⟩ := (hH n).1 hn
      exact Finset.mem_erase.mpr ⟨ne_of_lt hlt, (hLarger n).2 ⟨by omega, hgap⟩⟩
    have hle := Finset.card_le_card hsubset
    have herase := Finset.card_erase_add_one hFinLarger
    omega
  have hHrange : H ⊆ Finset.range (2 * g) := by
    intro n hn
    have hlt := ((hH n).1 hn).2.2
    exact Finset.mem_range.mpr (by omega)
  have hBH : B ⊆ H := Finset.filter_subset _ _

  let d : SerradillaFailACode := (F, ⟨H.card, ⟨H, B⟩⟩)
  refine ⟨d, ?_, ?_⟩
  · exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hFbound, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr hHcard, Finset.mem_sigma.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hHrange, rfl⟩, Finset.mem_powerset.mpr hBH⟩⟩⟩
  · ext n
    change (0 < n ∧ n ≤ F ∧
      (if 2 * n ≤ F then F - n ∉ B else n = F ∨ n ∈ H)) ↔ n ∉ S
    by_cases hn0 : n = 0
    · subst n
      simp [S.zero_mem]
    have hnpos := Nat.pos_of_ne_zero hn0
    by_cases hnF : n ≤ F
    · simp only [hnpos, hnF, true_and]
      by_cases hlow : 2 * n ≤ F
      · have hBmem : F - n ∈ B ↔ n ∈ S := by
          change F - n ∈ H.filter (fun i => F - i ∈ S) ↔ _
          have hcancel : F - (F - n) = n := by omega
          rw [Finset.mem_filter, hcancel]
          refine ⟨And.right, fun hnS => ⟨?_, hnS⟩⟩
          have hstrict : 2 * n < F := by
            by_contra! h
            have heq : n + n = F := by omega
            exact hFgap (by simpa only [heq] using S.add_mem hnS hnS)
          exact (hH _).2 ⟨hreflect hnF hnS, by omega, by omega⟩
        simp only [if_pos hlow, hBmem]
      · rw [if_neg hlow, hH]
        constructor
        · rintro (rfl | ⟨hn, _, _⟩)
          · exact hFgap
          · exact hn
        · intro hn
          by_cases heq : n = F
          · exact Or.inl heq
          · exact Or.inr ⟨hn, by omega, by omega⟩
    · have hnS : n ∈ S := by
        by_contra hgap
        exact hnF (hmax hgap)
      simp [hnF, hnS]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k _ g
  let eligible : Set (AddSubmonoid ℕ) := {S | serradillaFailAEligible g k S}
  let codes := serradillaFailACodes g k
  have hcode (S : eligible) : ∃ d ∈ codes, serradillaDecodeGaps d = serradillaGaps S.1 :=
    serradillaFailACode_exists S.2
  let encode (S : eligible) : codes :=
    ⟨Classical.choose (hcode S), (Classical.choose_spec (hcode S)).1⟩
  have hinjective : Function.Injective encode := by
    intro S T h
    have hdata : Classical.choose (hcode S) = Classical.choose (hcode T) :=
      congrArg Subtype.val h
    have hS := (Classical.choose_spec (hcode S)).2
    have hT := (Classical.choose_spec (hcode T)).2
    have hgaps : serradillaGaps S.1 = serradillaGaps T.1 :=
      hS.symm.trans ((congrArg serradillaDecodeGaps hdata).trans hT)
    apply Subtype.ext
    apply AddSubmonoid.ext
    intro n
    have hgap : n ∉ S.1 ↔ n ∉ T.1 := by
      change n ∈ serradillaGaps S.1 ↔ n ∈ serradillaGaps T.1
      rw [hgaps]
    simpa only [not_not] using not_congr hgap
  change eligible.ncard ≤ _
  calc
    eligible.ncard = Nat.card eligible := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card codes := Nat.card_le_card_of_injective encode hinjective
    _ = codes.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = _ := serradillaFailACodes_card g k
