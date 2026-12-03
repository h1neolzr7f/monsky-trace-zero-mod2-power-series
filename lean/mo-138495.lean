import OMAStatements.S_mo_138495

namespace OMA.S_mo_138495.Disproof

open PowerSeries Polynomial
open scoped Classical

-- Match the exact local instance used in OMAStatements.S_mo_138495
noncomputable local instance instAlgZMod2SeriesField : Algebra (ZMod 2) SeriesField :=
  ((algebraMap Series SeriesField).comp PowerSeries.C).toAlgebra

/-! ### Part 1: Basic ZMod 2 and PowerSeries coefficient lemmas -/

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma zmod2_add_cancel_triple (x y : ZMod 2) : x + (x + y) + y = 0 := by
  fin_cases x <;> fin_cases y <;> rfl

private lemma series_add_self (f : Series) : f + f = 0 := by
  ext n
  simp [zmod2_add_self]

private lemma series_add_sq (f g : Series) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  have h : (f + g) ^ 2 = f ^ 2 + (f * g + f * g) + g ^ 2 := by ring
  rw [h, series_add_self, add_zero]

private lemma series_add_pow_four (f g : Series) : (f + g) ^ 4 = f ^ 4 + g ^ 4 := by
  have h1 : (f + g) ^ 4 = ((f + g) ^ 2) ^ 2 := by ring
  have h2 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  have h3 : g ^ 4 = (g ^ 2) ^ 2 := by ring
  rw [h1, series_add_sq, series_add_sq, ← h2, ← h3]

private lemma coeff_F (n : ℕ) :
    PowerSeries.coeff n F = if ∃ k : ℕ, Odd k ∧ n = k ^ 2 then 1 else 0 := by
  simp [F]

private lemma coeff_G (N n : ℕ) :
    PowerSeries.coeff n (G N) = if N ∣ n then PowerSeries.coeff (n / N) F else 0 := by
  simp [G]

private lemma coeff_sq_series (f : Series) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let S := Finset.HasAntidiagonal.antidiagonal n
  have hsplit : ∑ p ∈ S, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S.filter (fun p ↦ p.1 = p.2), PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f +
      ∑ p ∈ S.filter (fun p ↦ p.1 ≠ p.2), PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have hoff : ∑ p ∈ S.filter (fun p ↦ p.1 ≠ p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
    apply Finset.sum_involution (fun p _ ↦ (p.2, p.1))
    · intro p _
      simp only [mul_comm (PowerSeries.coeff p.2 f), zmod2_add_self]
    · intro p hp _
      simp only [Finset.mem_filter] at hp
      intro heq
      exact hp.2 (congrArg Prod.fst heq).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, S] at hp ⊢
      exact ⟨by omega, Ne.symm hp.2⟩
    · intro p _
      simp
  rw [hoff, add_zero]
  split_ifs with hev
  · rcases hev with ⟨m, rfl⟩
    have hfilt : S.filter (fun p ↦ p.1 = p.2) = {(m, m)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq, S]
      omega
    rw [hfilt, Finset.sum_singleton, zmod2_mul_self]
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv]
  · have hfilt : S.filter (fun p ↦ p.1 = p.2) = ∅ := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false, S]
      rintro ⟨hab, rfl⟩
      exact hev ⟨a, hab.symm⟩
    rw [hfilt, Finset.sum_empty]

private lemma coeff_pow_four_series (f : Series) (n : ℕ) :
    PowerSeries.coeff n (f ^ 4) = if 4 ∣ n then PowerSeries.coeff (n / 4) f else 0 := by
  have h4 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h4, coeff_sq_series]
  by_cases h2 : Even n
  · rw [if_pos h2, coeff_sq_series]
    by_cases h4d : 4 ∣ n
    · have hev : Even (n / 2) := by
        rcases h4d with ⟨k, rfl⟩
        exact ⟨k, by omega⟩
      rw [if_pos hev, if_pos h4d]
      have hdiv : n / 2 / 2 = n / 4 := by omega
      rw [hdiv]
    · have hnev : ¬ Even (n / 2) := by
        rintro ⟨k, hk⟩
        rcases h2 with ⟨m, rfl⟩
        exact h4d ⟨k, by omega⟩
      rw [if_neg hnev, if_neg h4d]
  · have hn4 : ¬ (4 ∣ n) := by
      rintro ⟨k, rfl⟩
      exact h2 ⟨2 * k, by omega⟩
    rw [if_neg h2, if_neg hn4]

private lemma coeff_F_pow_four (r : ℕ) :
    PowerSeries.coeff r (F ^ 4) = if ∃ k : ℕ, Odd k ∧ r = 4 * k ^ 2 then 1 else 0 := by
  rw [coeff_pow_four_series, coeff_F]
  by_cases h2 : ∃ k : ℕ, Odd k ∧ r = 4 * k ^ 2
  · rcases h2 with ⟨k, hk, rfl⟩
    have h4 : 4 ∣ 4 * k ^ 2 := ⟨k ^ 2, rfl⟩
    have h1 : ∃ j : ℕ, Odd j ∧ 4 * k ^ 2 / 4 = j ^ 2 := ⟨k, hk, by omega⟩
    rw [if_pos h4, if_pos h1, if_pos ⟨k, hk, rfl⟩]
  · rw [if_neg h2]
    by_cases h4 : 4 ∣ r
    · rw [if_pos h4, if_neg]
      rintro ⟨k, hk, hkr⟩
      exact h2 ⟨k, hk, by omega⟩
    · rw [if_neg h4]

private lemma coeff_G3 (n : ℕ) :
    PowerSeries.coeff n (G 3) = if ∃ m : ℕ, Odd m ∧ n = 3 * m ^ 2 then 1 else 0 := by
  rw [coeff_G, coeff_F]
  by_cases h2 : ∃ m : ℕ, Odd m ∧ n = 3 * m ^ 2
  · rcases h2 with ⟨m, hm, rfl⟩
    have h3 : 3 ∣ 3 * m ^ 2 := ⟨m ^ 2, rfl⟩
    have h1 : ∃ j : ℕ, Odd j ∧ 3 * m ^ 2 / 3 = j ^ 2 := ⟨m, hm, by omega⟩
    rw [if_pos h3, if_pos h1, if_pos ⟨m, hm, rfl⟩]
  · rw [if_neg h2]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, if_neg]
      rintro ⟨m, hm, hmr⟩
      exact h2 ⟨m, hm, by omega⟩
    · rw [if_neg h3]

private lemma coeff_G3_pow_four (r : ℕ) :
    PowerSeries.coeff r (G 3 ^ 4) = if ∃ m : ℕ, Odd m ∧ r = 12 * m ^ 2 then 1 else 0 := by
  rw [coeff_pow_four_series, coeff_G3]
  by_cases h2 : ∃ m : ℕ, Odd m ∧ r = 12 * m ^ 2
  · rcases h2 with ⟨m, hm, rfl⟩
    have h4 : 4 ∣ 12 * m ^ 2 := ⟨3 * m ^ 2, by omega⟩
    have h1 : ∃ j : ℕ, Odd j ∧ 12 * m ^ 2 / 4 = 3 * j ^ 2 := ⟨m, hm, by omega⟩
    rw [if_pos h4, if_pos h1, if_pos ⟨m, hm, rfl⟩]
  · rw [if_neg h2]
    by_cases h4 : 4 ∣ r
    · rw [if_pos h4, if_neg]
      rintro ⟨m, hm, hmr⟩
      exact h2 ⟨m, hm, by omega⟩
    · rw [if_neg h4]

/-! ### Part 2: Involution proof of F^4 + G 3 * F + G 3^4 = 0 -/

private noncomputable def oddPairs (r : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (r + 1)) ×ˢ (Finset.range (r + 1))).filter
    fun p ↦ Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = r

private def tau (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 4 = p.2 % 4 then
    ((if 3 * p.2 ≤ p.1 then p.1 - 3 * p.2 else 3 * p.2 - p.1) / 2, (p.1 + p.2) / 2)
  else
    ((p.1 + 3 * p.2) / 2, (if p.2 ≤ p.1 then p.1 - p.2 else p.2 - p.1) / 2)

private lemma tau_mem_and_invol {r : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (oddPairs r).filter (fun q ↦ q.1 ≠ q.2 ∧ q.1 ≠ 3 * q.2)) :
    tau p ∈ (oddPairs r).filter (fun q ↦ q.1 ≠ q.2 ∧ q.1 ≠ 3 * q.2) ∧
    tau p ≠ p ∧ tau (tau p) = p := by
  rcases p with ⟨k, m⟩
  simp only [Finset.mem_filter, oddPairs, Finset.mem_product, Finset.mem_range] at hp
  rcases hp with ⟨⟨⟨_, _⟩, hk_odd, hm_odd, hkm⟩, hne1, hne3⟩
  rcases hk_odd with ⟨a, rfl⟩
  rcases hm_odd with ⟨b, rfl⟩
  by_cases hmod : (2 * a + 1) % 4 = (2 * b + 1) % 4
  · by_cases hle : 3 * (2 * b + 1) ≤ 2 * a + 1
    · -- Subcase 1a: k ≡ m (mod 4), k > 3m
      have htau : tau (2 * a + 1, 2 * b + 1) = (a - 3 * b - 1, a + b + 1) := by
        simp only [tau, if_pos hmod, if_pos hle]
        ext <;> dsimp <;> omega
      rw [htau]
      have hsub : (a - 3 * b - 1) + (3 * b + 1) = a := by omega
      have hquad : (a - 3 * b - 1) ^ 2 + 3 * (a + b + 1) ^ 2 = r := by nlinarith only [hkm, hsub]
      have hne_mod' : (a - 3 * b - 1) % 4 ≠ (a + b + 1) % 4 := by omega
      have hle' : ¬ (a + b + 1 ≤ a - 3 * b - 1) := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [Finset.mem_filter, oddPairs, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨?_, ?_⟩, ⟨(a - 3 * b - 2) / 2, by omega⟩, ⟨(a + b) / 2, by omega⟩, hquad⟩,
          by omega, by omega⟩
        · nlinarith only [hquad]
        · nlinarith only [hquad]
      · intro heq
        have := congrArg Prod.snd heq
        dsimp at this
        omega
      · simp only [tau, if_neg hne_mod', if_neg hle']
        ext <;> dsimp <;> omega
    · -- Subcase 1b: k ≡ m (mod 4), k < 3m
      have htau : tau (2 * a + 1, 2 * b + 1) = (3 * b + 1 - a, a + b + 1) := by
        simp only [tau, if_pos hmod, if_neg hle]
        ext <;> dsimp <;> omega
      rw [htau]
      have hsub : (3 * b + 1 - a) + a = 3 * b + 1 := by omega
      have hquad : (3 * b + 1 - a) ^ 2 + 3 * (a + b + 1) ^ 2 = r := by nlinarith only [hkm, hsub]
      have hmod' : (3 * b + 1 - a) % 4 = (a + b + 1) % 4 := by omega
      have hle' : ¬ (3 * (a + b + 1) ≤ 3 * b + 1 - a) := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [Finset.mem_filter, oddPairs, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨?_, ?_⟩, ⟨(3 * b - a) / 2, by omega⟩, ⟨(a + b) / 2, by omega⟩, hquad⟩,
          by omega, by omega⟩
        · nlinarith only [hquad]
        · nlinarith only [hquad]
      · intro heq
        have := congrArg Prod.snd heq
        dsimp at this
        omega
      · simp only [tau, if_pos hmod', if_neg hle']
        ext <;> dsimp <;> omega
  · by_cases hle : 2 * b + 1 ≤ 2 * a + 1
    · -- Subcase 2b: k ≢ m (mod 4), k > m
      have htau : tau (2 * a + 1, 2 * b + 1) = (a + 3 * b + 2, a - b) := by
        simp only [tau, if_neg hmod, if_pos hle]
        ext <;> dsimp <;> omega
      rw [htau]
      have hsub : (a - b) + b = a := by omega
      have hquad : (a + 3 * b + 2) ^ 2 + 3 * (a - b) ^ 2 = r := by nlinarith only [hkm, hsub]
      have hne_mod' : (a + 3 * b + 2) % 4 ≠ (a - b) % 4 := by omega
      have hle' : a - b ≤ a + 3 * b + 2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [Finset.mem_filter, oddPairs, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨?_, ?_⟩, ⟨(a + 3 * b + 1) / 2, by omega⟩, ⟨(a - b - 1) / 2, by omega⟩, hquad⟩,
          by omega, by omega⟩
        · nlinarith only [hquad]
        · nlinarith only [hquad]
      · intro heq
        have := congrArg Prod.fst heq
        dsimp at this
        omega
      · simp only [tau, if_neg hne_mod', if_pos hle']
        ext <;> dsimp <;> omega
    · -- Subcase 2a: k ≢ m (mod 4), k < m
      have htau : tau (2 * a + 1, 2 * b + 1) = (a + 3 * b + 2, b - a) := by
        simp only [tau, if_neg hmod, if_neg hle]
        ext <;> dsimp <;> omega
      rw [htau]
      have hsub : (b - a) + a = b := by omega
      have hquad : (a + 3 * b + 2) ^ 2 + 3 * (b - a) ^ 2 = r := by nlinarith only [hkm, hsub]
      have hmod' : (a + 3 * b + 2) % 4 = (b - a) % 4 := by omega
      have hle' : 3 * (b - a) ≤ a + 3 * b + 2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [Finset.mem_filter, oddPairs, Finset.mem_product, Finset.mem_range]
        refine ⟨⟨⟨?_, ?_⟩, ⟨(a + 3 * b + 1) / 2, by omega⟩, ⟨(b - a - 1) / 2, by omega⟩, hquad⟩,
          by omega, by omega⟩
        · nlinarith only [hquad]
        · nlinarith only [hquad]
      · intro heq
        have := congrArg Prod.fst heq
        dsimp at this
        omega
      · simp only [tau, if_pos hmod', if_pos hle']
        ext <;> dsimp <;> omega

private lemma coeff_G3_mul_F (r : ℕ) :
    PowerSeries.coeff r (G 3 * F) = ((oddPairs r).card : ZMod 2) := by
  rw [PowerSeries.coeff_mul]
  have h1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
        PowerSeries.coeff p.1 (G 3) * PowerSeries.coeff p.2 F =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal r).filter
        (fun p ↦ (∃ m : ℕ, Odd m ∧ p.1 = 3 * m ^ 2) ∧ (∃ k : ℕ, Odd k ∧ p.2 = k ^ 2)), (1 : ZMod 2) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [coeff_G3, coeff_F]
    split_ifs <;> simp_all
  rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  symm
  refine Finset.card_bij (fun p _ ↦ (3 * p.2 ^ 2, p.1 ^ 2)) ?_ ?_ ?_
  · intro p hp
    simp only [oddPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    exact ⟨by omega, ⟨p.2, hp.2.2.1, rfl⟩, ⟨p.1, hp.2.1, rfl⟩⟩
  · intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq] at heq
    have hm : p1.2 ^ 2 = p2.2 ^ 2 := by omega
    have hk : p1.1 ^ 2 = p2.1 ^ 2 := heq.2
    have h1' : p1.1 = p2.1 := by nlinarith
    have h2' : p1.2 = p2.2 := by nlinarith
    exact Prod.ext h1' h2'
  · intro q hq
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rcases hq with ⟨hsum, ⟨m, hm, hq1⟩, ⟨k, hk, hq2⟩⟩
    refine ⟨(k, m), ?_, ?_⟩
    · simp only [oddPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, hk, hm, by omega⟩
      · nlinarith
      · nlinarith
    · exact Prod.ext hq1.symm hq2.symm

private lemma F_G3_relation : F ^ 4 + G 3 * F + G 3 ^ 4 = 0 := by
  ext r
  simp only [map_add, map_zero, coeff_G3_mul_F, coeff_F_pow_four, coeff_G3_pow_four]
  let S := oddPairs r
  let A := S.filter (fun p ↦ p.1 = p.2)
  let B := S.filter (fun p ↦ p.1 = 3 * p.2)
  let T := S.filter (fun p ↦ p.1 ≠ p.2 ∧ p.1 ≠ 3 * p.2)
  have hS : (S.card : ZMod 2) = (A.card : ZMod 2) + (B.card : ZMod 2) + (T.card : ZMod 2) := by
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      simp only [A, B, S, oddPairs, Finset.mem_filter] at hpA hpB
      rcases hpA.1.2.2.1 with ⟨b, hb⟩
      omega
    have hdisjABT : Disjoint (A ∪ B) T := by
      rw [Finset.disjoint_left]
      intro p hpAB hpT
      simp only [A, B, T, Finset.mem_union, Finset.mem_filter] at hpAB hpT
      rcases hpAB with ⟨_, h⟩ | ⟨_, h⟩
      · exact hpT.2.1 h
      · exact hpT.2.2 h
    have hunion : (A ∪ B) ∪ T = S := by
      ext p
      simp only [A, B, T, Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard : S.card = A.card + B.card + T.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisjABT, Finset.card_union_of_disjoint hdisjAB]
    rw [hcard]
    push_cast
    rfl
  have hT : (T.card : ZMod 2) = 0 := by
    have hsum : (T.card : ZMod 2) = ∑ _p ∈ T, (1 : ZMod 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    apply Finset.sum_involution (fun p _ ↦ tau p)
    · intro _ _; exact zmod2_add_self 1
    · intro p hp _; exact (tau_mem_and_invol hp).2.1
    · intro p hp; exact (tau_mem_and_invol hp).1
    · intro p hp; exact (tau_mem_and_invol hp).2.2
  have hA : (A.card : ZMod 2) = if ∃ k : ℕ, Odd k ∧ r = 4 * k ^ 2 then 1 else 0 := by
    split_ifs with h
    · rcases h with ⟨k, hk, hr⟩
      have hAeq : A = {(k, k)} := by
        ext ⟨a, b⟩
        simp only [A, S, oddPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, _, hsum⟩, rfl⟩
          have : a ^ 2 = k ^ 2 := by omega
          have : a = k := by nlinarith
          exact ⟨this, this⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨⟨by nlinarith, by nlinarith⟩, hk, hk, by omega⟩, rfl⟩
      rw [hAeq, Finset.card_singleton]
      rfl
    · have hAeq : A = ∅ := by
        ext ⟨a, b⟩
        simp only [A, S, oddPairs, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, ha, _, hsum⟩, rfl⟩
        exact h ⟨a, ha, by omega⟩
      rw [hAeq, Finset.card_empty]
      rfl
  have hB : (B.card : ZMod 2) = if ∃ m : ℕ, Odd m ∧ r = 12 * m ^ 2 then 1 else 0 := by
    split_ifs with h
    · rcases h with ⟨m, hm, hr⟩
      have hBeq : B = {(3 * m, m)} := by
        ext ⟨a, b⟩
        simp only [B, S, oddPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, _, hsum⟩, rfl⟩
          have : b ^ 2 = m ^ 2 := by nlinarith
          have : b = m := by nlinarith
          exact ⟨by omega, this⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ?_, hm, by ring_nf; omega⟩, rfl⟩
          rcases hm with ⟨t, rfl⟩
          exact ⟨3 * t + 1, by omega⟩
      rw [hBeq, Finset.card_singleton]
      rfl
    · have hBeq : B = ∅ := by
        ext ⟨a, b⟩
        simp only [B, S, oddPairs, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, _, hb, hsum⟩, rfl⟩
        exact h ⟨b, hb, by nlinarith⟩
      rw [hBeq, Finset.card_empty]
      rfl
  rw [hS, hT, add_zero, hA, hB]
  exact zmod2_add_cancel_triple _ _

/-! ### Part 3: Splitting mod 3 and cube root identity (F + G 9)^3 = G 3 -/

private noncomputable def F1 : Series := F + G 9

private lemma coeff_G9_eq (n : ℕ) :
    PowerSeries.coeff n (G 9) = if 3 ∣ n then PowerSeries.coeff n F else 0 := by
  rw [coeff_G]
  by_cases h9 : 9 ∣ n
  · have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9
    rw [if_pos h9, if_pos h3, coeff_F, coeff_F]
    by_cases h1 : ∃ j : ℕ, Odd j ∧ n / 9 = j ^ 2
    · rcases h1 with ⟨j, hj, hjr⟩
      have h2 : ∃ k : ℕ, Odd k ∧ n = k ^ 2 := by
        refine ⟨3 * j, ?_, ?_⟩
        · rcases hj with ⟨t, rfl⟩
          exact ⟨3 * t + 1, by omega⟩
        · have : n = 9 * j ^ 2 := by omega
          linarith
      rw [if_pos ⟨j, hj, hjr⟩, if_pos h2]
    · rw [if_neg h1, if_neg]
      rintro ⟨k, hk, rfl⟩
      have h3k : 3 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      rcases h3k with ⟨j, rfl⟩
      have hj : Odd j := by
        rcases hk with ⟨t, ht⟩
        exact ⟨j / 2, by omega⟩
      have hsq : (3 * j) ^ 2 = 9 * j ^ 2 := by ring
      exact h1 ⟨j, hj, by omega⟩
  · rw [if_neg h9]
    by_cases h3 : 3 ∣ n
    · rw [if_pos h3, coeff_F]
      rw [if_neg]
      rintro ⟨k, _, rfl⟩
      have h3k : 3 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
      rcases h3k with ⟨j, rfl⟩
      exact h9 ⟨j ^ 2, by ring⟩
    · rw [if_neg h3]

private lemma coeff_F1 (n : ℕ) :
    PowerSeries.coeff n F1 = if 3 ∣ n then 0 else PowerSeries.coeff n F := by
  simp only [F1, map_add, coeff_G9_eq]
  split_ifs
  · exact zmod2_add_self _
  · rw [add_zero]

private lemma coeff_G3_mod3 {n : ℕ} (h : PowerSeries.coeff n (G 3) ≠ 0) : n % 3 = 0 := by
  rw [coeff_G] at h
  split_ifs at h with h3
  · omega
  · exact absurd rfl h

private lemma coeff_G9_mod3 {n : ℕ} (h : PowerSeries.coeff n (G 9) ≠ 0) : n % 3 = 0 := by
  rw [coeff_G9_eq] at h
  split_ifs at h with h3
  · omega
  · exact absurd rfl h

private lemma coeff_F1_mod3 {n : ℕ} (h : PowerSeries.coeff n F1 ≠ 0) : n % 3 = 1 := by
  rw [coeff_F1, coeff_F] at h
  split_ifs at h with h3 h1
  · exact absurd rfl h
  · rcases h1 with ⟨k, _, rfl⟩
    have h3k : k % 3 ≠ 0 := by
      intro h0
      exact h3 ⟨k * (k / 3), by nlinarith [Nat.div_add_mod k 3]⟩
    have hrem : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hrem with hrem | hrem
    · have := Nat.div_add_mod k 3
      have : k ^ 2 = 3 * (3 * (k / 3) ^ 2 + 2 * (k / 3)) + 1 := by nlinarith
      omega
    · have := Nat.div_add_mod k 3
      have : k ^ 2 = 3 * (3 * (k / 3) ^ 2 + 4 * (k / 3) + 1) + 1 := by nlinarith
      omega
  · exact absurd rfl h

private lemma coeff_mul_mod3 {f g : Series} {a b : ℕ}
    (hf : ∀ n, PowerSeries.coeff n f ≠ 0 → n % 3 = a)
    (hg : ∀ n, PowerSeries.coeff n g ≠ 0 → n % 3 = b) :
    ∀ n, PowerSeries.coeff n (f * g) ≠ 0 → n % 3 = (a + b) % 3 := by
  intro n hn
  rw [PowerSeries.coeff_mul] at hn
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 := hf p.1 (left_ne_zero_of_mul hpne)
  have h2 := hg p.2 (right_ne_zero_of_mul hpne)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  omega

private lemma coeff_sq_mod3 {f : Series} {a : ℕ}
    (hf : ∀ n, PowerSeries.coeff n f ≠ 0 → n % 3 = a) :
    ∀ n, PowerSeries.coeff n (f ^ 2) ≠ 0 → n % 3 = (2 * a) % 3 := by
  rw [sq]
  intro n hn
  have := coeff_mul_mod3 hf hf n hn
  omega

private lemma coeff_pow_four_mod3 {f : Series} {a : ℕ}
    (hf : ∀ n, PowerSeries.coeff n f ≠ 0 → n % 3 = a) :
    ∀ n, PowerSeries.coeff n (f ^ 4) ≠ 0 → n % 3 = a % 3 := by
  have h4 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h4]
  intro n hn
  have := coeff_sq_mod3 (coeff_sq_mod3 hf) n hn
  omega

private lemma F1_ne_zero : F1 ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [coeff_F1, coeff_F] at h1
  simp only [map_zero] at h1
  have h3 : ¬ (3 ∣ 1) := by decide
  have hodd : ∃ k : ℕ, Odd k ∧ 1 = k ^ 2 := ⟨1, ⟨0, rfl⟩, rfl⟩
  rw [if_neg h3, if_pos hodd] at h1
  exact one_ne_zero h1

private lemma F1_cube : F1 ^ 3 = G 3 := by
  have hF : F = F1 + G 9 := by
    simp only [F1, add_assoc, series_add_self, add_zero]
  have hrel := F_G3_relation
  rw [hF, series_add_pow_four] at hrel
  have hsplit : (F1 ^ 4 + G 3 * F1) + (G 9 ^ 4 + G 3 * G 9 + G 3 ^ 4) = 0 := by
    calc (F1 ^ 4 + G 3 * F1) + (G 9 ^ 4 + G 3 * G 9 + G 3 ^ 4)
        = (F1 ^ 4 + G 9 ^ 4) + G 3 * (F1 + G 9) + G 3 ^ 4 := by ring
      _ = 0 := hrel
  have hpart1 : ∀ n, PowerSeries.coeff n (F1 ^ 4 + G 3 * F1) ≠ 0 → n % 3 = 1 := by
    intro n hn
    rw [map_add] at hn
    by_cases h1 : PowerSeries.coeff n (F1 ^ 4) ≠ 0
    · exact coeff_pow_four_mod3 (fun _ ↦ coeff_F1_mod3) n h1
    · push Not at h1
      rw [h1, zero_add] at hn
      exact coeff_mul_mod3 (fun _ ↦ coeff_G3_mod3) (fun _ ↦ coeff_F1_mod3) n hn
  have hpart0 : ∀ n, PowerSeries.coeff n (G 9 ^ 4 + G 3 * G 9 + G 3 ^ 4) ≠ 0 → n % 3 = 0 := by
    intro n hn
    simp only [map_add] at hn
    by_cases h1 : PowerSeries.coeff n (G 9 ^ 4) ≠ 0
    · exact coeff_pow_four_mod3 (fun _ ↦ coeff_G9_mod3) n h1
    · push Not at h1
      by_cases h2 : PowerSeries.coeff n (G 3 * G 9) ≠ 0
      · exact coeff_mul_mod3 (fun _ ↦ coeff_G3_mod3) (fun _ ↦ coeff_G9_mod3) n h2
      · push Not at h2
        rw [h1, h2, zero_add, zero_add] at hn
        exact coeff_pow_four_mod3 (fun _ ↦ coeff_G3_mod3) n hn
  have hzero : F1 ^ 4 + G 3 * F1 = 0 := by
    ext n
    simp only [map_zero]
    by_cases hmod : n % 3 = 1
    · have h0 : PowerSeries.coeff n (G 9 ^ 4 + G 3 * G 9 + G 3 ^ 4) = 0 := by
        by_contra hne
        have := hpart0 n hne
        omega
      have heq := congrArg (PowerSeries.coeff n) hsplit
      simp only [map_add, map_zero, h0, add_zero] at heq
      exact heq
    · by_contra hne
      exact hmod (hpart1 n hne)
  have hfac : F1 * (F1 ^ 3 + G 3) = 0 := by
    calc F1 * (F1 ^ 3 + G 3) = F1 ^ 4 + G 3 * F1 := by ring
      _ = 0 := hzero
  have hcub : F1 ^ 3 + G 3 = 0 := (mul_eq_zero.mp hfac).resolve_left F1_ne_zero
  calc F1 ^ 3 = (F1 ^ 3 + G 3) + G 3 := by rw [add_assoc, series_add_self, add_zero]
    _ = 0 + G 3 := by rw [hcub]
    _ = G 3 := zero_add _

/-! ### Part 4: Transcendence of G 3, baseField 3 ≃ RatFunc (ZMod 2), and minpoly -/

private lemma G3_ne_zero : G 3 ≠ 0 := by
  intro h
  have h3 := congrArg (PowerSeries.coeff 3) h
  rw [coeff_G3] at h3
  simp only [map_zero] at h3
  have hm : ∃ m : ℕ, Odd m ∧ 3 = 3 * m ^ 2 := ⟨1, ⟨0, rfl⟩, rfl⟩
  rw [if_pos hm] at h3
  exact one_ne_zero h3

private lemma coeff_zero_G3 : PowerSeries.coeff 0 (G 3) = 0 := by
  rw [coeff_G3]
  rw [if_neg]
  rintro ⟨m, hm, hm0⟩
  rcases hm with ⟨t, rfl⟩
  have : 0 < 3 * (2 * t + 1) ^ 2 := by positivity
  omega

private lemma coeff_zero_aeval_G3 (p : Polynomial (ZMod 2)) :
    PowerSeries.coeff 0 (Polynomial.aeval (G 3) p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    cases n with
    | zero =>
      simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false, pow_succ]
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      simp [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_G3]

private lemma aeval_G3_eq_zero {p : Polynomial (ZMod 2)}
    (hp : Polynomial.aeval (G 3) p = 0) : p = 0 := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h d ih =>
    by_contra hp0
    have hc0 : p.coeff 0 = 0 := by
      rw [← coeff_zero_aeval_G3, hp, map_zero]
    have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr hc0
    rcases hdvd with ⟨q, rfl⟩
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hp0
    have hdeg : q.natDegree < d := by
      rw [← hn, Polynomial.natDegree_X_mul hq0]
      omega
    have hqeval : Polynomial.aeval (G 3) q = 0 := by
      rw [map_mul, Polynomial.aeval_X] at hp
      exact (mul_eq_zero.mp hp).resolve_left G3_ne_zero
    exact hq0 (ih q.natDegree hdeg hqeval rfl)

private lemma aeval_G3_injective :
    Function.Injective (Polynomial.aeval (R := ZMod 2) (G 3)) := by
  intro p q hpq
  have hsub : Polynomial.aeval (G 3) (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  exact sub_eq_zero.mp (aeval_G3_eq_zero hsub)

private noncomputable def g3K : baseField 3 :=
  ⟨inFractionField (G 3), IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

private lemma g3K_ne_zero : g3K ≠ 0 := by
  intro h
  have hval : inFractionField (G 3) = 0 := congrArg Subtype.val h
  exact G3_ne_zero (IsFractionRing.injective Series SeriesField (by simpa [inFractionField] using hval))

private lemma aeval_g3K_injective :
    Function.Injective (Polynomial.aeval (R := ZMod 2) g3K) := by
  intro p q hpq
  have hval : (Polynomial.aeval g3K p : SeriesField) = (Polynomial.aeval g3K q : SeriesField) :=
    congrArg Subtype.val hpq
  have hcomm : ∀ r : Polynomial (ZMod 2),
      (Polynomial.aeval g3K r : SeriesField) = inFractionField (Polynomial.aeval (G 3) r) := by
    intro r
    induction r using Polynomial.induction_on' with
    | add r1 r2 h1 h2 =>
      simp [map_add, inFractionField, h1, h2]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, map_mul, map_pow, inFractionField]
      congr 1
  rw [hcomm, hcomm] at hval
  exact aeval_G3_injective (IsFractionRing.injective Series SeriesField hval)

private noncomputable def ratFuncToK : RatFunc (ZMod 2) →ₐ[ZMod 2] baseField 3 :=
  IsFractionRing.liftAlgHom (g := Polynomial.aeval (R := ZMod 2) g3K) aeval_g3K_injective

private lemma ratFuncToK_X : ratFuncToK (RatFunc.X : RatFunc (ZMod 2)) = g3K := by
  change IsFractionRing.liftAlgHom (g := Polynomial.aeval (R := ZMod 2) g3K) aeval_g3K_injective
    (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X) = g3K
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact Polynomial.aeval_X g3K

private lemma ratFuncToK_bijective : Function.Bijective ratFuncToK := by
  refine ⟨ratFuncToK.injective, ?_⟩
  intro ⟨y, hy⟩
  let f : RatFunc (ZMod 2) →ₐ[ZMod 2] SeriesField :=
    (baseField 3).val.comp ratFuncToK
  have hle : baseField 3 ≤ f.fieldRange := by
    rw [baseField, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨RatFunc.X, by simp [f, ratFuncToK_X, g3K]⟩
  obtain ⟨r, hr⟩ := hle hy
  exact ⟨r, Subtype.ext hr⟩

private noncomputable def equivRatFunc : RatFunc (ZMod 2) ≃ₐ[ZMod 2] baseField 3 :=
  AlgEquiv.ofBijective ratFuncToK ratFuncToK_bijective

private lemma equivRatFunc_X : equivRatFunc (RatFunc.X : RatFunc (ZMod 2)) = g3K :=
  ratFuncToK_X

private lemma no_cube_root_g3K : ∀ β : baseField 3, β ^ 3 ≠ g3K := by
  intro β hβ
  let r : RatFunc (ZMod 2) := equivRatFunc.symm β
  have hr : r ^ 3 = RatFunc.X := by
    apply equivRatFunc.injective
    rw [map_pow, AlgEquiv.apply_symm_apply, hβ, equivRatFunc_X]
  obtain ⟨p, q, hq, hrpq⟩ := IsFractionRing.div_surjective (A := Polynomial (ZMod 2)) r
  have hq0 : q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq
  have hqa : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq0
  have heq_rf : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (p ^ 3) =
      algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) (Polynomial.X * q ^ 3) := by
    rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X]
    rw [← hrpq, div_pow] at hr
    have hq3 : algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) q ^ 3 ≠ 0 := pow_ne_zero 3 hqa
    exact (div_eq_iff hq3).mp hr
  have heq : p ^ 3 = Polynomial.X * q ^ 3 :=
    IsFractionRing.injective (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) heq_rf
  have hp0 : p ≠ 0 := by
    intro hp0
    rw [hp0, zero_pow (by decide : 3 ≠ 0)] at heq
    have : Polynomial.X * q ^ 3 ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 3 hq0)
    exact this heq.symm
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_mul (pow_ne_zero 3 hq0),
    Polynomial.natDegree_pow] at hdeg
  omega

/-! ### Part 5: Irreducibility of X^4 + g3K * X + g3K^4 and minimal polynomial of F -/

private lemma irred_X4_add_X_add_1 :
    Irreducible (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  set p : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1
  have hdegp : p.natDegree = 4 := by
    have h1 : (Polynomial.X ^ 4 : Polynomial (ZMod 2)).natDegree = 4 := Polynomial.natDegree_X_pow 4
    have h2 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree < 4 := by
      calc (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree
          ≤ max (Polynomial.X : Polynomial (ZMod 2)).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ < 4 := by simp
    have : p = Polynomial.X ^ 4 + (Polynomial.X + 1) := by ring
    rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdegp
    omega
  have hno_root : ∀ x : ZMod 2, p.eval x ≠ 0 := by
    intro x
    have hx : x = 0 ∨ x = 1 := by
      fin_cases x
      · left; rfl
      · right; rfl
    rcases hx with rfl | rfl
    · simp [p]
    · simp [p]; decide
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hp0)
    have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hp0)
    have hdegab : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdegp]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree ha0, ha]
      rfl
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb0, hb]
        rfl
      · exfalso
        have hroot_of_deg1 : ∀ q : Polynomial (ZMod 2), q.natDegree = 1 → q ∣ p → False := by
          intro q hq1 hdvd
          have hlc : q.leadingCoeff = 1 :=
            zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
              rw [h] at hq1; simp at hq1)
          have hqeq : q = Polynomial.X + Polynomial.C (q.coeff 0) := by
            ext n
            match n with
            | 0 => simp
            | 1 =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
                add_zero]
              simpa [Polynomial.leadingCoeff, hq1] using hlc
            | k + 2 =>
              simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C_succ,
                add_zero]
              have hne : 1 ≠ k + 2 := by omega
              rw [if_neg hne]
              exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rcases hdvd with ⟨r, hr⟩
          set c0 : ZMod 2 := q.coeff 0
          have hev := congrArg (Polynomial.eval c0) hr
          rw [Polynomial.eval_mul, hqeq] at hev
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
            zmod2_add_self, zero_mul] at hev
          exact hno_root c0 hev
        have hcase : a.natDegree = 1 ∨ b.natDegree = 1 ∨ (a.natDegree = 2 ∧ b.natDegree = 2) := by
          omega
        rcases hcase with ha1 | hb1 | ⟨ha2, hb2⟩
        · exact hroot_of_deg1 a ha1 ⟨b, hab⟩
        · exact hroot_of_deg1 b hb1 ⟨a, by rw [hab, mul_comm]⟩
        · have hdeg2_eq : ∀ q : Polynomial (ZMod 2), q.natDegree = 2 → q ∣ p →
              q = Polynomial.X ^ 2 + Polynomial.X + 1 := by
            intro q hq2 hdvd
            have hlc : q.leadingCoeff = 1 :=
              zmod2_eq_one_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by
                rw [h] at hq2; simp at hq2)
            have hqform : q = Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) * Polynomial.X +
                Polynomial.C (q.coeff 0) := by
              ext n
              match n with
              | 0 => simp
              | 1 => simp
              | 2 =>
                simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, ite_true,
                  Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C_succ, add_zero]
                simpa [Polynomial.leadingCoeff, hq2] using hlc
              | k + 3 =>
                have hgt : q.natDegree < k + 3 := by omega
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
                simp [Polynomial.coeff_X_pow, show k + 3 ≠ 2 by omega]
            rcases hdvd with ⟨r, hr⟩
            have hq0 : q.eval 0 ≠ 0 := by
              intro h0
              exact hno_root 0 (by rw [hr, Polynomial.eval_mul, h0, zero_mul])
            have hq1 : q.eval 1 ≠ 0 := by
              intro h1
              exact hno_root 1 (by rw [hr, Polynomial.eval_mul, h1, zero_mul])
            have hc0 : q.coeff 0 = 1 := by
              rw [hqform] at hq0
              simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
                Polynomial.eval_X, Polynomial.eval_C, zero_pow (by decide : 2 ≠ 0),
                mul_zero, add_zero, zero_add] at hq0
              exact zmod2_eq_one_of_ne_zero hq0
            have hc1 : q.coeff 1 = 1 := by
              rw [hqform] at hq1
              simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
                Polynomial.eval_X, Polynomial.eval_C, one_pow, mul_one, hc0] at hq1
              have hne1 : q.coeff 1 ≠ 0 := by
                intro h0
                rw [h0, add_zero] at hq1
                exact hq1 (zmod2_add_self 1)
              exact zmod2_eq_one_of_ne_zero hne1
            rw [hqform, hc0, hc1]
            simp
          have haeq := hdeg2_eq a ha2 ⟨b, hab⟩
          have hbeq := hdeg2_eq b hb2 ⟨a, by rw [hab, mul_comm]⟩
          rw [haeq, hbeq] at hab
          have hc2 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 2) hab
          have hlhs : p.coeff 2 = 0 := by
            simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
          have hrhs : ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) *
              (Polynomial.X ^ 2 + Polynomial.X + 1)).coeff 2 = 1 := by
            have hchar : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
            have hsq : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) *
                (Polynomial.X ^ 2 + Polynomial.X + 1) = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
              calc (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1)
                  = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 +
                      2 * (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X) := by ring
                _ = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by rw [hchar, zero_mul, add_zero]
            rw [hsq]
            simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
          rw [hlhs, hrhs] at hc2
          exact zero_ne_one hc2

private noncomputable def Qpoly : Polynomial (Polynomial (ZMod 2)) :=
  Polynomial.X ^ 4 + Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.X ^ 4)

private lemma Qpoly_monic : Qpoly.Monic := by
  have hdeg : (Polynomial.C Polynomial.X * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 4) : Polynomial (Polynomial (ZMod 2))).degree <
      (Polynomial.X ^ 4 : Polynomial (Polynomial (ZMod 2))).degree := by
    rw [Polynomial.degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (Polynomial.C (Polynomial.X : Polynomial (ZMod 2))).degree ≤ 0 :=
        Polynomial.degree_C_le
      have h2 : (Polynomial.X : Polynomial (Polynomial (ZMod 2))).degree = 1 := Polynomial.degree_X
      rw [h2]
      exact lt_of_le_of_lt (add_le_add h1 le_rfl) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hadd : Qpoly = Polynomial.X ^ 4 +
      (Polynomial.C Polynomial.X * Polynomial.X + Polynomial.C (Polynomial.X ^ 4)) := by
    unfold Qpoly; ring
  rw [hadd]
  exact (Polynomial.monic_X_pow 4).add_of_left hdeg

private lemma Qpoly_irreducible : Irreducible Qpoly := by
  let ev1 : Polynomial (ZMod 2) →+* ZMod 2 := Polynomial.evalRingHom 1
  have hmap : Qpoly.map ev1 = Polynomial.X ^ 4 + Polynomial.X + 1 := by
    simp [Qpoly, ev1]
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have hmapu : IsUnit (Qpoly.map ev1) := hu.map (Polynomial.mapRingHom ev1)
    rw [hmap] at hmapu
    exact irred_X4_add_X_add_1.not_isUnit hmapu
  · intro A B hAB
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hAB, Qpoly_monic.leadingCoeff]
    have hA_unit_lc : IsUnit A.leadingCoeff := isUnit_of_dvd_one ⟨B.leadingCoeff, hlc.symm⟩
    have hB_unit_lc : IsUnit B.leadingCoeff :=
      isUnit_of_dvd_one ⟨A.leadingCoeff, by rw [mul_comm, hlc]⟩
    have hunit_eq_one : ∀ u : Polynomial (ZMod 2), IsUnit u → u = 1 := by
      intro u hu
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hu0 : u ≠ 0 := hu.ne_zero
      have hcoeff0 : u.coeff 0 ≠ 0 := by
        intro hc
        apply hu0
        ext n
        cases n with
        | zero => exact hc
        | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h1 : u.coeff 0 = 1 := zmod2_eq_one_of_ne_zero hcoeff0
      ext n
      cases n with
      | zero => simpa using h1
      | succ k =>
        rw [Polynomial.coeff_one]
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.natDegree < k + 1)]
    have hA_monic : A.Monic := hunit_eq_one A.leadingCoeff hA_unit_lc
    have hB_monic : B.Monic := hunit_eq_one B.leadingCoeff hB_unit_lc
    have hmapAB : Polynomial.X ^ 4 + Polynomial.X + 1 = A.map ev1 * B.map ev1 := by
      rw [← hmap, hAB, Polynomial.map_mul]
    rcases irred_X4_add_X_add_1.isUnit_or_isUnit hmapAB with hAu | hBu
    · left
      have hdeg0 : A.natDegree = 0 := by
        have := Polynomial.natDegree_eq_zero_of_isUnit hAu
        rwa [hA_monic.natDegree_map] at this
      have hA1 : A = 1 := Polynomial.eq_one_of_monic_natDegree_zero hA_monic hdeg0
      rw [hA1]
      exact isUnit_one
    · right
      have hdeg0 : B.natDegree = 0 := by
        have := Polynomial.natDegree_eq_zero_of_isUnit hBu
        rwa [hB_monic.natDegree_map] at this
      have hB1 : B = 1 := Polynomial.eq_one_of_monic_natDegree_zero hB_monic hdeg0
      rw [hB1]
      exact isUnit_one

private noncomputable def minpolyP : Polynomial (baseField 3) :=
  Polynomial.X ^ 4 + Polynomial.C g3K * Polynomial.X + Polynomial.C (g3K ^ 4)

private lemma minpolyP_monic : minpolyP.Monic := by
  have hQmap : Qpoly.map (equivRatFunc.toRingHom.comp
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) = minpolyP := by
    simp [Qpoly, minpolyP, RatFunc.algebraMap_X, equivRatFunc_X]
  rw [← hQmap]
  exact Qpoly_monic.map _

private lemma minpolyP_irreducible : Irreducible minpolyP := by
  have hirred_rf : Irreducible (Qpoly.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) :=
    (Qpoly_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc (ZMod 2))).mp
      Qpoly_irreducible
  let e := Polynomial.mapEquiv equivRatFunc.toRingEquiv
  have hmap : e (Qpoly.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) = minpolyP := by
    change (Qpoly.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))).map
      equivRatFunc.toRingHom = minpolyP
    rw [Polynomial.map_map]
    simp [Qpoly, minpolyP, RatFunc.algebraMap_X, equivRatFunc_X]
  rw [← hmap, irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have : IsUnit (Qpoly.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) := by
      simpa using hu.map e.symm.toRingHom
    exact hirred_rf.not_isUnit this
  · intro a b hab
    have hpre : Qpoly.map (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2))) =
        e.symm a * e.symm b := by
      rw [← map_mul, ← hab, RingEquiv.symm_apply_apply]
    rcases hirred_rf.isUnit_or_isUnit hpre with ha | hb
    · left; simpa using ha.map e.toRingHom
    · right; simpa using hb.map e.toRingHom

private lemma minpolyP_aeval_F : Polynomial.aeval (inFractionField F) minpolyP = 0 := by
  have h : (inFractionField F) ^ 4 + inFractionField (G 3) * inFractionField F +
      (inFractionField (G 3)) ^ 4 = 0 := by
    have h0 := congrArg inFractionField F_G3_relation
    simpa [inFractionField, map_add, map_mul, map_pow, map_zero] using h0
  simpa [minpolyP, g3K] using h

private lemma minpoly_F_eq : minpoly (baseField 3) (inFractionField F) = minpolyP :=
  (minpoly.eq_of_irreducible_of_monic minpolyP_irreducible minpolyP_aeval_F minpolyP_monic).symm

private lemma isIntegral_F_baseField : IsIntegral (baseField 3) (inFractionField F) :=
  ⟨minpolyP, minpolyP_monic, minpolyP_aeval_F⟩

private lemma minpolyP_natDegree : minpolyP.natDegree = 4 := by
  have hQmap : Qpoly.map (equivRatFunc.toRingHom.comp
      (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))) = minpolyP := by
    simp [Qpoly, minpolyP, RatFunc.algebraMap_X, equivRatFunc_X]
  rw [← hQmap, Qpoly_monic.natDegree_map]
  have hQdeg : Qpoly.natDegree = (Qpoly.map (Polynomial.evalRingHom 1)).natDegree :=
    (Qpoly_monic.natDegree_map _).symm
  rw [hQdeg]
  have hmap : Qpoly.map (Polynomial.evalRingHom 1) = Polynomial.X ^ 4 + Polynomial.X + 1 := by
    simp [Qpoly]
  rw [hmap]
  have h1 : (Polynomial.X ^ 4 : Polynomial (ZMod 2)).natDegree = 4 := Polynomial.natDegree_X_pow 4
  have h2 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree < 4 := by
    calc (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree
        ≤ max (Polynomial.X : Polynomial (ZMod 2)).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ < 4 := by simp
  have : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) =
      Polynomial.X ^ 4 + (Polynomial.X + 1) := by ring
  rw [this, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

/-! ### Part 6: PowerBasis of extensionField 3, Trace = 0, and witness traceZero -/

private noncomputable def pb3 : PowerBasis (baseField 3) (extensionField 3) :=
  IntermediateField.adjoin.powerBasis isIntegral_F_baseField

private lemma pb3_dim : pb3.dim = 4 := by
  change (minpoly (baseField 3) (inFractionField F)).natDegree = 4
  rw [minpoly_F_eq, minpolyP_natDegree]

private lemma pb3_gen_val : (pb3.gen : SeriesField) = inFractionField F := rfl

private lemma pb3_gen_pow_four :
    pb3.gen ^ 4 = algebraMap (baseField 3) (extensionField 3) g3K * pb3.gen +
      algebraMap (baseField 3) (extensionField 3) (g3K ^ 4) := by
  apply Subtype.ext
  have h0 : (inFractionField F) ^ 4 + inFractionField (G 3) * inFractionField F +
      (inFractionField (G 3)) ^ 4 = 0 := by
    have := congrArg inFractionField F_G3_relation
    simpa [inFractionField, map_add, map_mul, map_pow, map_zero] using this
  have hchar : ∀ x : SeriesField, x + x = 0 := by
    intro x
    have h11 : (1 : SeriesField) + 1 = 0 := by
      have := congrArg inFractionField (series_add_self 1)
      simpa [inFractionField] using this
    calc x + x = (1 + 1) * x := by ring
      _ = 0 := by rw [h11, zero_mul]
  change (inFractionField F) ^ 4 =
      inFractionField (G 3) * inFractionField F + (inFractionField (G 3)) ^ 4
  calc (inFractionField F) ^ 4
      = ((inFractionField F) ^ 4 + inFractionField (G 3) * inFractionField F +
          (inFractionField (G 3)) ^ 4) +
        (inFractionField (G 3) * inFractionField F + (inFractionField (G 3)) ^ 4) := by
        have := hchar (inFractionField (G 3) * inFractionField F + (inFractionField (G 3)) ^ 4)
        linear_combination -this
    _ = 0 + (inFractionField (G 3) * inFractionField F + (inFractionField (G 3)) ^ 4) := by
        rw [h0]
    _ = inFractionField (G 3) * inFractionField F + (inFractionField (G 3)) ^ 4 := zero_add _

private lemma trace_pb3_gen_sq :
    Algebra.trace (baseField 3) (extensionField 3) (pb3.gen ^ 2) = 0 := by
  rw [Algebra.trace_eq_matrix_trace pb3.basis (pb3.gen ^ 2)]
  rw [Matrix.trace]
  let e : Fin 4 ≃ Fin pb3.dim := finCongr pb3_dim.symm
  rw [← Equiv.sum_comp e]
  rw [Fin.sum_univ_four]
  have hdiag : ∀ i : Fin 4,
      Algebra.leftMulMatrix pb3.basis (pb3.gen ^ 2) (e i) (e i) = 0 := by
    intro i
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    have hbi : pb3.basis (e i) = pb3.gen ^ (i : ℕ) := by
      rw [PowerBasis.basis_eq_pow]
      rfl
    rw [hbi]
    have hrepr_pow : ∀ (k : Fin 4), pb3.basis.repr (pb3.gen ^ (k : ℕ)) (e i) =
        if k = i then 1 else 0 := by
      intro k
      have hbk : pb3.gen ^ (k : ℕ) = pb3.basis (e k) := by
        rw [PowerBasis.basis_eq_pow]
        rfl
      rw [hbk, Module.Basis.repr_self]
      by_cases hki : k = i
      · subst hki; simp
      · rw [if_neg hki, Finsupp.single_eq_of_ne (fun h ↦ hki (e.injective h.symm))]
    fin_cases i
    · simpa using hrepr_pow 2
    · have : pb3.gen ^ 2 * pb3.gen ^ 1 = pb3.gen ^ 3 := by ring
      rw [this]
      simpa using hrepr_pow 3
    · have hmul : pb3.gen ^ 2 * pb3.gen ^ 2 =
          g3K • pb3.gen ^ (1 : Fin 4).val + (g3K ^ 4) • pb3.gen ^ (0 : Fin 4).val := by
        calc pb3.gen ^ 2 * pb3.gen ^ 2 = pb3.gen ^ 4 := by ring
          _ = algebraMap (baseField 3) (extensionField 3) g3K * pb3.gen +
              algebraMap (baseField 3) (extensionField 3) (g3K ^ 4) := pb3_gen_pow_four
          _ = g3K • pb3.gen ^ 1 + (g3K ^ 4) • pb3.gen ^ 0 := by
              simp [Algebra.smul_def]
      rw [hmul, map_add, map_smul, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rw [hrepr_pow 1, hrepr_pow 0]
      simp
    · have hmul : pb3.gen ^ 2 * pb3.gen ^ 3 =
          g3K • pb3.gen ^ (2 : Fin 4).val + (g3K ^ 4) • pb3.gen ^ (1 : Fin 4).val := by
        calc pb3.gen ^ 2 * pb3.gen ^ 3 = pb3.gen ^ 4 * pb3.gen := by ring
          _ = (algebraMap (baseField 3) (extensionField 3) g3K * pb3.gen +
              algebraMap (baseField 3) (extensionField 3) (g3K ^ 4)) * pb3.gen := by
              rw [pb3_gen_pow_four]
          _ = g3K • pb3.gen ^ 2 + (g3K ^ 4) • pb3.gen ^ 1 := by
              simp only [Algebra.smul_def, pow_one]
              ring
      rw [hmul, map_add, map_smul, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
      rw [hrepr_pow 2, hrepr_pow 1]
      simp
  simp [Matrix.diag, hdiag]

private lemma isIntegral_F_polyBase : IsIntegral (polynomialBase 3) (inFractionField F) := by
  let g3P : polynomialBase 3 :=
    ⟨inFractionField (G 3), Algebra.subset_adjoin (Set.mem_singleton _)⟩
  let q : Polynomial (polynomialBase 3) :=
    Polynomial.X ^ 4 + Polynomial.C g3P * Polynomial.X + Polynomial.C (g3P ^ 4)
  refine ⟨q, ?_, ?_⟩
  · have hdeg : (Polynomial.C g3P * Polynomial.X + Polynomial.C (g3P ^ 4) :
        Polynomial (polynomialBase 3)).degree <
        (Polynomial.X ^ 4 : Polynomial (polynomialBase 3)).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
        have h1 : (Polynomial.C g3P).degree ≤ 0 := Polynomial.degree_C_le
        have h2 : (Polynomial.X : Polynomial (polynomialBase 3)).degree = 1 := Polynomial.degree_X
        rw [h2]
        exact lt_of_le_of_lt (add_le_add h1 le_rfl) (by decide)
      · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hadd : q = Polynomial.X ^ 4 + (Polynomial.C g3P * Polynomial.X + Polynomial.C (g3P ^ 4)) := by
      simp [q, add_assoc]
    rw [hadd]
    exact (Polynomial.monic_X_pow 4).add_of_left hdeg
  · have h0 := congrArg inFractionField F_G3_relation
    simpa [q, g3P, inFractionField, map_add, map_mul, map_pow, map_zero] using h0

private lemma coeff_G3_mul_F_sq_odd (n : ℕ)
    (hn : PowerSeries.coeff n (G 3 * F ^ 2) ≠ 0) : Odd n := by
  rw [PowerSeries.coeff_mul] at hn
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h1 : PowerSeries.coeff p.1 (G 3) ≠ 0 := left_ne_zero_of_mul hpne
  have h2 : PowerSeries.coeff p.2 (F ^ 2) ≠ 0 := right_ne_zero_of_mul hpne
  rw [coeff_G3] at h1
  split_ifs at h1 with hm
  · rcases hm with ⟨m, hm_odd, hp1⟩
    rw [coeff_sq_series] at h2
    split_ifs at h2 with hev
    · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rcases hm_odd with ⟨t, rfl⟩
      rcases hev with ⟨s, hp2⟩
      have : p.1 = 3 * (2 * t + 1) ^ 2 := hp1
      exact ⟨6 * t ^ 2 + 6 * t + 1 + s, by nlinarith⟩
    · exact absurd rfl h2
  · exact absurd rfl h1

private lemma mem_ext3_witness : inFractionField (G 3 * F ^ 2) ∈ extensionField 3 := by
  rw [inFractionField, map_mul, map_pow]
  have hG3 : inFractionField (G 3) ∈ extensionField 3 :=
    IntermediateField.algebraMap_mem (extensionField 3) g3K
  have hF : inFractionField F ∈ extensionField 3 :=
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  exact (extensionField 3).mul_mem hG3 ((extensionField 3).pow_mem hF 2)

private lemma traceZero_witness : traceZero 3 (G 3 * F ^ 2) := by
  refine ⟨⟨mem_ext3_witness, ?_, coeff_G3_mul_F_sq_odd⟩, mem_ext3_witness, ?_⟩
  · rw [inFractionField, map_mul, map_pow]
    have hG3 : IsIntegral (polynomialBase 3) (inFractionField (G 3)) := by
      let g3P : polynomialBase 3 :=
        ⟨inFractionField (G 3), Algebra.subset_adjoin (Set.mem_singleton _)⟩
      exact isIntegral_algebraMap (x := g3P)
    exact hG3.mul (isIntegral_F_polyBase.pow 2)
  · have heq : (⟨inFractionField (G 3 * F ^ 2), mem_ext3_witness⟩ : extensionField 3) =
        g3K • pb3.gen ^ 2 := by
      apply Subtype.ext
      simp [inFractionField, Algebra.smul_def, g3K, pb3_gen_val]
    rw [heq, LinearMap.map_smul, trace_pb3_gen_sq, smul_zero]

/-! ### Part 7: Final contradiction -/

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_138495.main) := by
  intro hmain
  have h3 := hmain 3 Nat.prime_three ⟨1, rfl⟩
  have hmem : G 3 * F ^ 2 ∈ {g : Series | traceZero 3 g} := traceZero_witness
  rw [h3] at hmem
  rcases hmem with ⟨a, b, ha_int, ha_supp, _hb_int, hb_supp, hab⟩
  -- Split G 3 * F ^ 2 = G 3 * G 9 ^ 2 + G 3 * F1 ^ 2
  have hF : F = G 9 + F1 := by
    simp only [F1, add_comm F (G 9), ← add_assoc, series_add_self, zero_add]
  have hg_split : G 3 * F ^ 2 = G 3 * G 9 ^ 2 + G 3 * F1 ^ 2 := by
    rw [hF, series_add_sq, mul_add]
  have hsupp_sq : supportedOn 3 IsSquare (G 3 * G 9 ^ 2) := by
    intro n hn
    have hmod := coeff_mul_mod3 (fun _ ↦ coeff_G3_mod3)
      (coeff_sq_mod3 (fun _ ↦ coeff_G9_mod3)) n hn
    have hn0 : (n : ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      omega
    rw [hn0]
    exact ⟨0, by simp⟩
  have hsupp_nsq : supportedOn 3 (fun r ↦ ¬ IsSquare r) (G 3 * F1 ^ 2) := by
    intro n hn
    have hmod : n % 3 = 2 := by
      have := coeff_mul_mod3 (fun _ ↦ coeff_G3_mod3)
        (coeff_sq_mod3 (fun _ ↦ coeff_F1_mod3)) n hn
      omega
    have hn2 : (n : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, hmod]
      rfl
    rw [hn2]
    rintro ⟨y, hy⟩
    fin_cases y <;> revert hy <;> decide
  -- Deduce a = G 3 * G 9 ^ 2 by disjoint supports mod 3
  have ha_eq : a = G 3 * G 9 ^ 2 := by
    ext n
    by_cases hsq : IsSquare (n : ZMod 3)
    · have hb0 : PowerSeries.coeff n b = 0 := by
        by_contra hne
        exact hb_supp n hne hsq
      have h20 : PowerSeries.coeff n (G 3 * F1 ^ 2) = 0 := by
        by_contra hne
        exact hsupp_nsq n hne hsq
      have heq := congrArg (PowerSeries.coeff n) (hab.trans hg_split)
      simp only [map_add, hb0, h20, add_zero] at heq
      exact heq
    · have ha0 : PowerSeries.coeff n a = 0 := by
        by_contra hne
        exact hsq (ha_supp n hne)
      have h10 : PowerSeries.coeff n (G 3 * G 9 ^ 2) = 0 := by
        by_contra hne
        exact hsq (hsupp_sq n hne)
      rw [ha0, h10]
  -- Deduce inFractionField F1 ∈ extensionField 3
  have hG3_mem : inFractionField (G 3) ∈ extensionField 3 :=
    IntermediateField.algebraMap_mem (extensionField 3) g3K
  have hG3_ne : inFractionField (G 3) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Series SeriesField)).mpr G3_ne_zero
  have ha_mem : inFractionField (G 3 * G 9 ^ 2) ∈ extensionField 3 := ha_eq ▸ ha_int.1
  have hG9sq_mem : inFractionField (G 9 ^ 2) ∈ extensionField 3 := by
    have hdiv : inFractionField (G 9 ^ 2) =
        inFractionField (G 3 * G 9 ^ 2) / inFractionField (G 3) := by
      have hmul : inFractionField (G 3 * G 9 ^ 2) =
          inFractionField (G 3) * inFractionField (G 9 ^ 2) := map_mul _ _ _
      rw [hmul, mul_div_cancel_left₀ _ hG3_ne]
    rw [hdiv]
    exact (extensionField 3).div_mem ha_mem hG3_mem
  have hFsq_mem : inFractionField (F ^ 2) ∈ extensionField 3 := by
    rw [inFractionField, map_pow]
    exact (extensionField 3).pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) 2
  have hF1sq_mem : inFractionField (F1 ^ 2) ∈ extensionField 3 := by
    have hsq : F1 ^ 2 = F ^ 2 + G 9 ^ 2 := series_add_sq F (G 9)
    rw [hsq, inFractionField, map_add]
    exact (extensionField 3).add_mem hFsq_mem hG9sq_mem
  have hF1_mem : inFractionField F1 ∈ extensionField 3 := by
    have hF1sq_ne : inFractionField (F1 ^ 2) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective Series SeriesField)).mpr (pow_ne_zero 2 F1_ne_zero)
    have hdiv : inFractionField F1 = inFractionField (G 3) / inFractionField (F1 ^ 2) := by
      rw [← F1_cube]
      have h3 : inFractionField (F1 ^ 3) = inFractionField F1 * inFractionField (F1 ^ 2) := by
        simp only [inFractionField, ← map_mul]
        congr 1
        ring
      rw [h3, mul_div_cancel_right₀ _ hF1sq_ne]
    rw [hdiv]
    exact (extensionField 3).div_mem hG3_mem hF1sq_mem
  -- Take the field norm of F1 in extensionField 3 over baseField 3
  let x : extensionField 3 := ⟨inFractionField F1, hF1_mem⟩
  have hx3 : x ^ 3 = algebraMap (baseField 3) (extensionField 3) g3K := by
    apply Subtype.ext
    have := congrArg inFractionField F1_cube
    simpa [x, g3K, inFractionField, map_pow] using this
  have hnorm : (Algebra.norm (baseField 3) x) ^ 3 = g3K ^ 4 := by
    rw [← map_pow, hx3, Algebra.norm_algebraMap_of_basis pb3.basis, Fintype.card_fin, pb3_dim]
  let β : baseField 3 := Algebra.norm (baseField 3) x / g3K
  have hβ3 : β ^ 3 = g3K := by
    simp only [β, div_pow, hnorm]
    have hg3 : g3K ^ 3 ≠ 0 := pow_ne_zero 3 g3K_ne_zero
    rw [div_eq_iff hg3]
    ring
  exact no_cube_root_g3K β hβ3

end OMA.S_mo_138495.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_138495.main) :=
  OMA.S_mo_138495.Disproof.disproof_aux
