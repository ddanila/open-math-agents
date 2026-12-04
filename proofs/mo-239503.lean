import OMAStatements.S_mo_239503

namespace ModularDiscrepancy

def difference {n : ℕ} (a b : ZMod n) : ZMod n × ZMod n →+ ZMod n where
  toFun p := a * p.1 - b * p.2
  map_zero' := by simp
  map_add' p q := by
    change a * (p.1 + q.1) - b * (p.2 + q.2) =
      (a * p.1 - b * p.2) + (a * q.1 - b * q.2)
    ring

theorem kernel_card_ge {n : ℕ} [NeZero n] (a b : ZMod n) :
    n ≤ Nat.card (difference a b).ker := by
  let f := difference a b
  have he := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, Nat.card_prod, Nat.card_zmod] at he
  have hle : Nat.card f.range ≤ n :=
    calc
      _ ≤ Nat.card (ZMod n) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = n := Nat.card_zmod n
  change n ≤ Nat.card f.ker
  nlinarith [NeZero.pos n, Nat.mul_le_mul_left (Nat.card f.ker) hle]

theorem kernel_card_ge_twice {m : ℕ} [NeZero m] (a b : ZMod (2 * m)) :
    4 * m ≤ Nat.card (difference (2 * a) (2 * b)).ker := by
  let : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  let f := difference (2 * a) (2 * b)
  have hdiv : 2 ∣ 2 * m := dvd_mul_right _ _
  let π := (ZMod.castHom hdiv (ZMod 2)).toAddMonoidHom
  have hsurj : Function.Surjective π := ZMod.castHom_surjective hdiv
  have hπ := π.ker.card_mul_index
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hsurj,
    AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at hπ
  have hm : Nat.card π.ker = m := by omega
  have hs : f.range ≤ π.ker := by
    rintro z ⟨p, rfl⟩
    change (ZMod.castHom hdiv (ZMod 2)) (2 * a * p.1 - 2 * b * p.2) = 0
    simp only [map_sub, map_mul, map_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul, sub_zero]
  have hle : Nat.card f.range ≤ m :=
    calc
      _ ≤ Nat.card π.ker := Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hs)
      _ = m := hm
  have he := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, Nat.card_prod, Nat.card_zmod] at he
  have hmpos := NeZero.pos m
  change 4 * m ≤ Nat.card f.ker
  nlinarith [Nat.mul_le_mul_left (Nat.card f.ker) hle]

theorem kernel_sum_lower (m : ℕ) [NeZero m] :
    10 * m ^ 3 ≤
      ∑ p : Fin (2 * m) × Fin (2 * m),
        Nat.card (difference (p.1.val : ZMod (2 * m)) (p.2.val : ZMod (2 * m))).ker := by
  classical
  let : NeZero (2 * m) := ⟨by have := NeZero.pos m; omega⟩
  let evenIndex (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by have := i.isLt; omega⟩
  let evenPair (p : Fin m × Fin m) : Fin (2 * m) × Fin (2 * m) :=
    (evenIndex p.1, evenIndex p.2)
  have heven : Function.Injective evenPair := by
    intro a b h
    apply Prod.ext
    · apply Fin.ext
      have hh := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.1.val) h
      change 2 * a.1.val = 2 * b.1.val at hh
      omega
    · apply Fin.ext
      have hh := congrArg (fun p : Fin (2 * m) × Fin (2 * m) => p.2.val) h
      change 2 * a.2.val = 2 * b.2.val at hh
      omega
  let E := Finset.univ.image evenPair
  let count (p : Fin (2 * m) × Fin (2 * m)) :=
    Nat.card (difference (p.1.val : ZMod (2 * m)) (p.2.val : ZMod (2 * m))).ker
  have hE : E.card = m * m := by
    simp [E, Finset.card_image_of_injective _ heven]
  have hterm (p : Fin (2 * m) × Fin (2 * m)) (_ : p ∈ Finset.univ) :
      2 * m + (if p ∈ E then 2 * m else 0) ≤ count p := by
    by_cases h : p ∈ E
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h
      have hcount := kernel_card_ge_twice (m := m)
        (q.1.val : ZMod (2 * m)) (q.2.val : ZMod (2 * m))
      simp only [if_pos h, count, evenPair, evenIndex, Nat.cast_mul, Nat.cast_ofNat]
      omega
    · simpa only [if_neg h, add_zero, count] using
        kernel_card_ge (p.1.val : ZMod (2 * m)) (p.2.val : ZMod (2 * m))
  have hs := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_prod, Fintype.card_fin, Finset.sum_ite_mem, Finset.univ_inter, hE] at hs
  change 10 * m ^ 3 ≤ ∑ p, count p
  calc
    10 * m ^ 3 = 2 * m * (2 * m) * (2 * m) + m * m * (2 * m) := by ring
    _ ≤ _ := hs

open OMA.S_mo_239503

def positiveResidueEquiv (n : ℕ) [NeZero n] : ↑(Finset.Icc 1 n) ≃ ZMod n where
  toFun x := x.val
  invFun z := ⟨(z - 1).val + 1, Finset.mem_Icc.mpr
    ⟨Nat.succ_pos _, Nat.succ_le_of_lt (ZMod.val_lt _)⟩⟩
  left_inv x := by
    apply Subtype.ext
    have hx := Finset.mem_Icc.mp x.property
    have he : (x.val : ZMod n) - 1 = ((x.val - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hx.1, Nat.cast_one]
    change ((x.val : ZMod n) - 1).val + 1 = x.val
    rw [he, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega
  right_inv z := by
    change (((z - 1).val + 1 : ℕ) : ZMod n) = z
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, sub_add_cancel]

def coefficientEquiv (n : ℕ) [NeZero n] : Fin n ≃ ↑(Finset.Icc 1 n) :=
  let c : Fin n ≃ ZMod n :=
    ⟨fun i => i.val, fun z => ⟨z.val, ZMod.val_lt z⟩,
      fun i => Fin.ext (by change (i.val : ZMod n).val = i.val; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]),
      ZMod.natCast_zmod_val⟩
  c.trans (positiveResidueEquiv n).symm

theorem coefficientEquiv_natCast (n : ℕ) [NeZero n] (i : Fin n) :
    ((coefficientEquiv n i).val : ZMod n) = i.val := by
  exact (positiveResidueEquiv n).apply_symm_apply _

theorem full_box_solution_count (n : ℕ) [NeZero n] :
    (sol n (fun _ => 1) (fun _ => n)).card =
      ∑ p : Fin n × Fin n,
        Nat.card (difference (p.1.val : ZMod n) (p.2.val : ZMod n)).ker := by
  classical
  let I := ↑(Finset.Icc 1 n)
  let c := coefficientEquiv n
  let e := positiveResidueEquiv n
  let A := ↑(sol n (fun _ => 1) (fun _ => n))
  let B := Σ p : Fin n × Fin n,
    (difference (p.1.val : ZMod n) (p.2.val : ZMod n)).ker
  have box_mem (p : (ℕ × ℕ) × (ℕ × ℕ)) :
      p ∈ box (fun _ => 1) (fun _ => n) ↔
        p.1.1 ∈ Finset.Icc 1 n ∧ p.1.2 ∈ Finset.Icc 1 n ∧
        p.2.1 ∈ Finset.Icc 1 n ∧ p.2.2 ∈ Finset.Icc 1 n := by
    simp only [box, Finset.mem_product, and_assoc]
  have congruence (a b c d : ℕ) :
      a * b ≡ c * d [MOD n] ↔ (a : ZMod n) * b - (c : ZMod n) * d = 0 := by
    rw [sub_eq_zero, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  let forward (p : A) : B := by
    have h := Finset.mem_filter.mp p.property
    have hbox := (box_mem p.val).mp h.1
    let a : I := ⟨p.val.1.1, hbox.1⟩
    let b : I := ⟨p.val.1.2, hbox.2.1⟩
    let z : I := ⟨p.val.2.1, hbox.2.2.1⟩
    let w : I := ⟨p.val.2.2, hbox.2.2.2⟩
    refine ⟨(c.symm a, c.symm z), ⟨(e b, e w), ?_⟩⟩
    change ((c.symm a).val : ZMod n) * (b.val : ZMod n) -
      ((c.symm z).val : ZMod n) * (w.val : ZMod n) = 0
    rw [← coefficientEquiv_natCast, ← coefficientEquiv_natCast]
    change ((c (c.symm a)).val : ZMod n) * (b.val : ZMod n) -
      ((c (c.symm z)).val : ZMod n) * (w.val : ZMod n) = 0
    rw [c.apply_symm_apply, c.apply_symm_apply]
    exact (congruence _ _ _ _).mp h.2
  let backward (p : B) : A := by
    let a := c p.1.1
    let b := e.symm p.2.val.1
    let z := c p.1.2
    let w := e.symm p.2.val.2
    refine ⟨((a.val, b.val), (z.val, w.val)), Finset.mem_filter.mpr
      ⟨(box_mem _).mpr ⟨a.property, b.property, z.property, w.property⟩, ?_⟩⟩
    apply (congruence _ _ _ _).mpr
    change ((c p.1.1).val : ZMod n) * e (e.symm p.2.val.1) -
      ((c p.1.2).val : ZMod n) * e (e.symm p.2.val.2) = 0
    rw [coefficientEquiv_natCast, coefficientEquiv_natCast, e.apply_symm_apply, e.apply_symm_apply]
    exact p.2.property
  let equiv : A ≃ B :=
    ⟨forward, backward, by
      intro p
      apply Subtype.ext
      simp only [forward, backward, Equiv.apply_symm_apply, Equiv.symm_apply_apply], by
      intro p
      have hfirst : (forward (backward p)).fst = p.fst :=
        Prod.ext (c.symm_apply_apply _) (c.symm_apply_apply _)
      have hval : (forward (backward p)).snd.val = p.snd.val :=
        Prod.ext (e.apply_symm_apply _) (e.apply_symm_apply _)
      generalize forward (backward p) = t at hfirst hval ⊢
      rcases p with ⟨p, x⟩
      rcases t with ⟨t, y⟩
      change t = p at hfirst
      subst t
      have he : y = x := Subtype.ext hval
      subst y
      rfl⟩
  calc
    _ = Nat.card A := by simp [A, Nat.card_eq_fintype_card]
    _ = Nat.card B := Nat.card_congr equiv
    _ = _ := Nat.card_sigma

end ModularDiscrepancy

open Filter Asymptotics ModularDiscrepancy OMA.S_mo_239503

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239503.main) := by
  rintro ⟨C, n₀, h⟩
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hcD : C ≤ D := le_max_left _ _
  have small := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).pow
    (n := 2) (by decide)
  have εpos : 0 < 1 / (8 * D) := by positivity
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (small.bound εpos)
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let m := k + n₀ + 2
  have hm : 0 < m := by dsimp [m]; omega
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero (2 * m) := ⟨by omega⟩
  have hn : 2 ≤ 2 * m := by dsimp [m]; omega
  have hstart : n₀ ≤ 2 * m := by dsimp [m]; omega
  have hnp : ¬ (2 * m).Prime := by
    intro hp
    rcases (Nat.Prime.dvd_mul hp).mp (dvd_rfl : 2 * m ∣ 2 * m) with hd | hd
    · have hh := Nat.le_of_dvd (by decide : 0 < 2) hd
      dsimp [m] at hh
      omega
    · have hh := Nat.le_of_dvd hm hd
      omega
  have hab (i : Fin 4) : 1 ≤ (1 : ℕ) ∧ 1 < 2 * m ∧ 2 * m ≤ 2 * m := by omega
  have hbound := h (2 * m) hstart hn hnp (fun _ => 1) (fun _ => 2 * m) hab
  have hsol : 10 * m ^ 3 ≤ (sol (2 * m) (fun _ => 1) (fun _ => 2 * m)).card := by
    rw [full_box_solution_count]
    exact kernel_sum_lower m
  have hbox : (box (fun _ => 1) (fun _ => 2 * m)).card = (2 * m) ^ 4 := by
    simp [box, pow_succ]
    ring
  let x : ℝ := (2 * m : ℕ)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < 2 * m by omega)
  have hrx : R ≤ x := hk.le.trans (by dsimp [x, m]; exact_mod_cast (show k ≤ 2 * (k + n₀ + 2) by omega))
  have hsqrt : Real.sqrt (x ^ 4) = x ^ 2 := by
    rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  rw [hbox, Nat.cast_pow] at hbound
  change |((sol (2 * m) (fun _ => 1) (fun _ => 2 * m)).card : ℝ) - x ^ 4 / x|
      ≤ C * Real.sqrt (x ^ 4) * Real.log x ^ 2 at hbound
  rw [hsqrt, show x ^ 4 / x = x ^ 3 by field_simp] at hbound
  have hsl : (5 / 4 : ℝ) * x ^ 3 ≤ (sol (2 * m) (fun _ => 1) (fun _ => 2 * m)).card := by
    calc
      _ = (↑(10 * m ^ 3 : ℕ) : ℝ) := by dsimp [x]; push_cast; ring
      _ ≤ _ := by exact_mod_cast hsol
  have hl := hR x hrx
  have hrpow : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le]
  simp only [Real.norm_eq_abs, hrpow, abs_of_pos hx] at hl
  rw [abs_of_nonneg (sq_nonneg (Real.log x))] at hl
  have H : x / 4 ≤ C * Real.log x ^ 2 := by
    apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos hx))
    have hh := (le_abs_self _).trans hbound
    nlinarith
  have upper : C * Real.log x ^ 2 ≤ x / 8 := by
    calc
      _ ≤ D * Real.log x ^ 2 := mul_le_mul_of_nonneg_right hcD (sq_nonneg _)
      _ ≤ D * (1 / (8 * D) * x) := mul_le_mul_of_nonneg_left hl hD.le
      _ = _ := by field_simp
  linarith
