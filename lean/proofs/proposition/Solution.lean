import Target

lemma sh_dirs (d : ℤ × ℤ) : d ∈ axialDirs ↔
    d = (1,0) ∨ d = (0,1) ∨ d = (-1,1) ∨ d = (-1,0) ∨ d = (0,-1) ∨ d = (1,-1) := by
  simp only [axialDirs, Set.mem_insert_iff, Set.mem_singleton_iff]

open scoped ComplexConjugate

noncomputable def shVec (p : ℤ × ℤ) : ℂ :=
  ⟨(2 * (p.1 : ℝ) + p.2) / 2, (p.2 : ℝ) * Real.sqrt 3 / 2⟩

lemma shVec_add (p q : ℤ × ℤ) : shVec (p + q) = shVec p + shVec q := by
  apply Complex.ext <;> simp [shVec] <;> ring

lemma shVec_sub (p q : ℤ × ℤ) : shVec (p - q) = shVec p - shVec q := by
  apply Complex.ext <;> simp [shVec] <;> ring

lemma shVec_inj : Function.Injective shVec := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [shVec] at hi hr
  have ey : (y : ℝ) = v := mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0)
    (by linarith)
  have ex : (x : ℝ) = u := by linarith
  exact Prod.ext (by exact_mod_cast ex) (by exact_mod_cast ey)

lemma sh_norm_sq (x y : ℤ) :
    ‖shVec (x,y)‖ ^ 2 = (x : ℝ)^2 + x*y + (y : ℝ)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [shVec]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (y : ℝ)^2 / 4 * h

lemma sh_unit (d : ℤ × ℤ) (hd : d ∈ axialDirs) : ‖shVec d‖ = 1 := by
  have hs : ‖shVec d‖ ^ 2 = 1 := by
    simp only [axialDirs, Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [sh_norm_sq]
  nlinarith [norm_nonneg (shVec d)]

lemma sh_small (x y : ℤ) (h : ‖shVec (x,y)‖ ≤ 2) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ -2 ≤ x+y ∧ x+y ≤ 2 := by
  have hq : (x : ℝ)^2 + x*y + (y : ℝ)^2 ≤ 4 := by
    rw [← sh_norm_sq]
    nlinarith [norm_nonneg (shVec (x,y))]
  have bnd (z : ℤ) (hz : 3 * (z : ℝ)^2 ≤ 16) : -2 ≤ z ∧ z ≤ 2 := by
    have hz' : 3 * z^2 ≤ 16 := by exact_mod_cast hz
    constructor <;> by_contra! hn <;> nlinarith
  have h1 := bnd x (by nlinarith [sq_nonneg ((x : ℝ) + 2*y)])
  have h2 := bnd y (by nlinarith [sq_nonneg (2*(x : ℝ) + y)])
  have h3 := bnd (x+y) (by push_cast; nlinarith [sq_nonneg ((x : ℝ) - y)])
  omega

-- Every possible center displacement is the sum of two unit moves.
lemma sh_sum_moves (d : ℤ × ℤ) (h : ‖shVec d‖ ≤ 2) :
    ∃ e ∈ axialDirs, ∃ f ∈ axialDirs, d = e + f := by
  obtain ⟨x,y⟩ := d
  obtain ⟨hx,hx',hy,hy',hs,hs'⟩ := sh_small x y h
  simp only [sh_dirs]
  interval_cases x <;> interval_cases y <;> try omega
  · exact ⟨(-1,0), by decide, (-1,0), by decide, by decide⟩
  · exact ⟨(-1,1), by decide, (-1,0), by decide, by decide⟩
  · exact ⟨(-1,1), by decide, (-1,1), by decide, by decide⟩
  · exact ⟨(-1,0), by decide, (0,-1), by decide, by decide⟩
  · exact ⟨(-1,1), by decide, (0,-1), by decide, by decide⟩
  · exact ⟨(0,1), by decide, (-1,0), by decide, by decide⟩
  · exact ⟨(0,1), by decide, (-1,1), by decide, by decide⟩
  · exact ⟨(0,-1), by decide, (0,-1), by decide, by decide⟩
  · exact ⟨(-1,0), by decide, (1,-1), by decide, by decide⟩
  · exact ⟨(1,0), by decide, (-1,0), by decide, by decide⟩
  · exact ⟨(1,0), by decide, (-1,1), by decide, by decide⟩
  · exact ⟨(0,1), by decide, (0,1), by decide, by decide⟩
  · exact ⟨(0,-1), by decide, (1,-1), by decide, by decide⟩
  · exact ⟨(1,0), by decide, (0,-1), by decide, by decide⟩
  · exact ⟨(0,1), by decide, (1,-1), by decide, by decide⟩
  · exact ⟨(1,0), by decide, (0,1), by decide, by decide⟩
  · exact ⟨(1,-1), by decide, (1,-1), by decide, by decide⟩
  · exact ⟨(1,0), by decide, (1,-1), by decide, by decide⟩
  · exact ⟨(1,0), by decide, (1,0), by decide, by decide⟩

-- The nonzero sum of two unit vectors determines their product, hence the unordered pair.
lemma sh_product (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    z * w * conj (z + w) = z + w := by
  rw [map_add]
  calc
    _ = w * (z * conj z) + z * (w * conj w) := by ring
    _ = _ := by simp [Complex.mul_conj, ← Complex.sq_norm, hz, hw, add_comm]

lemma sh_roots (z w e f : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hs : z+w = e+f) (hne : z+w ≠ 0) :
    z = e ∨ z = f := by
  have hp : z*w = e*f := by
    apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hne)
    rw [sh_product z w hz hw, hs, sh_product e f he hf]
  have hh : (z-e)*(z-f) = 0 := by linear_combination z * hs - hp
  simpa only [mul_eq_zero, sub_eq_zero] using hh

lemma sh_neg (d : ℤ × ℤ) (h : d ∈ axialDirs) : -d ∈ axialDirs := by
  rw [sh_dirs] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma sh_intersection (u v : ℤ × ℤ) (hn : u ≠ v) (z : ℂ)
    (hu : ‖z - shVec u‖ = 1) (hv : ‖z - shVec v‖ = 1) :
    ∃ p, shVec p = z ∧ u-p ∈ axialDirs ∧ v-p ∈ axialDirs := by
  have hv' : ‖shVec v - z‖ = 1 := by rwa [norm_sub_rev]
  have hs : z - shVec u + (shVec v - z) = shVec (v-u) := by rw [shVec_sub]; ring
  have hh : ‖shVec (v-u)‖ ≤ 2 := by
    rw [← hs]
    exact (norm_add_le _ _).trans (by rw [hu,hv']; norm_num)
  obtain ⟨e,he,f,hf,hef⟩ := sh_sum_moves _ hh
  have hne : z - shVec u + (shVec v - z) ≠ 0 := by
    rw [hs, shVec_sub, sub_ne_zero]
    exact shVec_inj.ne hn.symm
  rw [hef, shVec_add] at hs
  rcases sh_roots _ _ _ _ hu hv' (sh_unit _ he) (sh_unit _ hf) hs hne with h | h
  · refine ⟨u+e, ?_, ?_, ?_⟩
    · rw [shVec_add, ← h]; ring
    · simpa using sh_neg _ he
    · rw [← sub_sub, hef, add_sub_cancel_left]; exact hf
  · refine ⟨u+f, ?_, ?_, ?_⟩
    · rw [shVec_add, ← h]; ring
    · simpa using sh_neg _ hf
    · rw [← sub_sub, hef, add_sub_cancel_right]; exact he

noncomputable def shMap (a b : ℂ) (u : ℤ × ℤ) := a + (b-a) * shVec u

lemma shMap_inj {a b : ℂ} (hab : a ≠ b) : Function.Injective (shMap a b) := by
  intro u v h
  exact shVec_inj (mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) (add_left_cancel h))

lemma sh_normalize {a b : ℂ} (hab : a ≠ b) (p : ℂ) (u : ℤ × ℤ)
    (h : ‖p - shMap a b u‖ = ‖a-b‖) : ‖(p-a)/(b-a) - shVec u‖ = 1 := by
  have hne := sub_ne_zero.mpr hab.symm
  rw [show (p-a)/(b-a) - shVec u = (p - shMap a b u)/(b-a) by
    unfold shMap; field_simp; ring, norm_div, h, norm_sub_rev, div_self (norm_ne_zero_iff.mpr hne)]

lemma sh_radius (a b : ℂ) (u p : ℤ × ℤ) (h : u-p ∈ axialDirs) :
    ‖shMap a b p - shMap a b u‖ = ‖a-b‖ := by
  rw [norm_sub_rev, show shMap a b u - shMap a b p = (b-a)*shVec (u-p) by
    rw [shVec_sub]; unfold shMap; ring, norm_mul, sh_unit _ h, mul_one, norm_sub_rev]

lemma sh_circle {a b : ℂ} (hab : a ≠ b) (n : ℕ) :
    circleV a b n = shMap a b '' (seedGrowth 2 n) := by
  induction n with
  | zero =>
    have h0 : shVec (0,0) = 0 := by apply Complex.ext <;> norm_num [shVec]
    have h1 : shVec (1,0) = 1 := by apply Complex.ext <;> norm_num [shVec]
    have hseed : seedGrowth 2 0 = {(0,0), (1,0)} := by
      ext p
      simp only [seedGrowth, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j,hj,rfl⟩
        interval_cases j <;> simp
      · rintro (rfl|rfl)
        · exact ⟨0, by decide, by simp⟩
        · exact ⟨1, by decide, by simp⟩
    rw [circleV, hseed, Set.image_insert_eq, Set.image_singleton]
    simp [shMap, h0, h1]
  | succ n ih =>
    rw [circleV, seedGrowth, ih]
    ext p
    constructor
    · rintro (⟨u,hu,rfl⟩ | ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hne,h1,h2⟩)
      · exact ⟨u, Or.inl hu, rfl⟩
      · have hn : u ≠ v := fun e => hne (congrArg _ e)
        obtain ⟨q,hq,hd,he⟩ := sh_intersection u v hn _
          (sh_normalize hab p u h1) (sh_normalize hab p v h2)
        refine ⟨q, Or.inr ⟨u,hu,v,hv,hn,hd,he⟩, ?_⟩
        unfold shMap
        rw [hq, mul_div_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
        ring
    · rintro ⟨q,hq,rfl⟩
      rcases hq with h | ⟨u,hu,v,hv,hn,hd,he⟩
      · exact Or.inl ⟨q,h,rfl⟩
      · exact Or.inr ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,(shMap_inj hab).ne hn,
          sh_radius _ _ _ _ hd, sh_radius _ _ _ _ he⟩

lemma sh_grow (p : ℤ × ℤ) (S : Set (ℤ × ℤ)) :
    p ∈ growStep S ↔ p ∈ S ∨
      ∃ d ∈ axialDirs, ∃ e ∈ axialDirs, d ≠ e ∧ p+d ∈ S ∧ p+e ∈ S := by
  apply or_congr_right
  constructor
  · rintro ⟨q,hq,r,hr,hne,hd,he⟩
    exact ⟨q-p,hd,r-p,he,fun h => hne (by simpa using congrArg (fun t => t+p) h),
      by simpa using hq, by simpa using hr⟩
  · rintro ⟨d,hd,e,he,hne,hq,hr⟩
    exact ⟨p+d,hq,p+e,hr,fun h => hne (add_left_cancel h), by simpa, by simpa⟩

def shHex (A L u v : ℤ) : Prop :=
  0 ≤ u ∧ u ≤ L ∧ 0 ≤ v ∧ v ≤ L ∧ A ≤ u+v ∧ u+v ≤ 2*L-A

def shPlus (A L u v : ℤ) (d : ℤ × ℤ) : Prop :=
  shHex A L (u+d.1-d.2) (v+d.1+2*d.2)

-- Each side has just one move that can reach across it by two units.
lemma sh_limit {A L u v : ℤ} {d : ℤ × ℤ} (hd : d ∈ axialDirs)
    (h : shPlus A L u v d) :
    (d = (1,-1) ∨ -1 ≤ u) ∧ (d = (-1,1) ∨ u ≤ L+1) ∧
    (d = (0,1) ∨ -1 ≤ v) ∧ (d = (0,-1) ∨ v ≤ L+1) ∧
    (d = (1,0) ∨ A-1 ≤ u+v) ∧ (d = (-1,0) ∨ u+v ≤ 2*L-A+1) := by
  rw [sh_dirs] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [shPlus, shHex] at h <;> exact ⟨by first | left; rfl | right; omega,
      by first | left; rfl | right; omega, by first | left; rfl | right; omega,
      by first | left; rfl | right; omega, by first | left; rfl | right; omega,
      by first | left; rfl | right; omega⟩

lemma sh_expand {A L u v : ℤ}
    (h : shHex A L u v ∨ ∃ d ∈ axialDirs, ∃ e ∈ axialDirs,
      d ≠ e ∧ shPlus A L u v d ∧ shPlus A L u v e) :
    shHex (A+1) (L+2) (u+1) (v+1) := by
  rcases h with h | ⟨d,hd,e,he,hne,h1,h2⟩
  · unfold shHex at *
    omega
  have both {k : ℤ × ℤ} {P : Prop} (h : d = k ∨ P) (g : e = k ∨ P) : P :=
    h.elim (fun hk => g.resolve_left (fun ek => hne (hk.trans ek.symm))) id
  obtain ⟨a,b,c,i,j,k⟩ := sh_limit hd h1
  obtain ⟨a',b',c',i',j',k'⟩ := sh_limit he h2
  have ha := both a a'
  have hb := both b b'
  have hc := both c c'
  have hi := both i i'
  have hj := both j j'
  have hk := both k k'
  unfold shHex
  omega

def shPair (A L u v : ℤ) : Prop :=
  ∃ d ∈ axialDirs, ∃ e ∈ axialDirs, d ≠ e ∧ shPlus A L u v d ∧ shPlus A L u v e

-- Handle the two diagonal boundaries first, then the four coordinate boundaries.
lemma sh_diag {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1)) (hb : u+v = A-1) :
    shPair A L u v := by
  unfold shHex at h
  simp only [shPair, sh_dirs, shPlus, shHex]
  by_cases hc : 1 ≤ u
  · exact ⟨(1,0), by decide, (0,1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(1,0), by decide, (1,-1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩

lemma sh_top {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1)) (hb : u+v = 2*L-A+1) :
    shPair A L u v := by
  unfold shHex at h
  simp only [shPair, sh_dirs, shPlus, shHex]
  by_cases hc : u ≤ L-1
  · exact ⟨(-1,0), by decide, (0,-1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(-1,0), by decide, (-1,1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩

lemma sh_left {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1))
    (hs : A ≤ u+v) (ht : u+v ≤ 2*L-A) (hb : u = -1) :
    shPair A L u v := by
  unfold shHex at h
  simp only [shPair, sh_dirs, shPlus, shHex]
  by_cases hc : v ≤ A+1
  · exact ⟨(1,-1), by decide, (1,0), by decide, by decide, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(1,-1), by decide, (0,-1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩

lemma sh_right {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1))
    (hs : A ≤ u+v) (ht : u+v ≤ 2*L-A) (hb : u = L+1) :
    shPair A L u v := by
  unfold shHex at h
  simp only [shPair, sh_dirs, shPlus, shHex]
  by_cases hc : L-v ≤ A+1
  · exact ⟨(-1,1), by decide, (-1,0), by decide, by decide, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(-1,1), by decide, (0,1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩

lemma sh_bottom {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1))
    (hs : A ≤ u+v) (ht : u+v ≤ 2*L-A) (hb : v = -1) :
    shPair A L u v := by
  unfold shHex at h
  simp only [shPair, sh_dirs, shPlus, shHex]
  by_cases hc : u ≤ A+1
  · exact ⟨(0,1), by decide, (1,0), by decide, by decide, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0,1), by decide, (-1,1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩

lemma sh_high {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1))
    (hs : A ≤ u+v) (ht : u+v ≤ 2*L-A) (hb : v = L+1) :
    shPair A L u v := by
  unfold shHex at h
  simp only [shPair, sh_dirs, shPlus, shHex]
  by_cases hc : L-u ≤ A+1
  · exact ⟨(0,-1), by decide, (-1,0), by decide, by decide, by dsimp; omega, by dsimp; omega⟩
  · exact ⟨(0,-1), by decide, (1,-1), by decide, by decide, by dsimp; omega, by dsimp; omega⟩

lemma sh_fill {A L u v : ℤ} (ha : 3 ≤ A) (hl : A+2 ≤ L)
    (h : shHex (A+1) (L+2) (u+1) (v+1)) : shHex A L u v ∨ shPair A L u v := by
  have hw := h
  unfold shHex at hw
  by_cases h1 : u+v = A-1
  · exact Or.inr (sh_diag ha hl h h1)
  by_cases h2 : u+v = 2*L-A+1
  · exact Or.inr (sh_top ha hl h h2)
  have hs : A ≤ u+v := by omega
  have ht : u+v ≤ 2*L-A := by omega
  by_cases h3 : u = -1
  · exact Or.inr (sh_left ha hl h hs ht h3)
  by_cases h4 : u = L+1
  · exact Or.inr (sh_right ha hl h hs ht h4)
  by_cases h5 : v = -1
  · exact Or.inr (sh_bottom ha hl h hs ht h5)
  by_cases h6 : v = L+1
  · exact Or.inr (sh_high ha hl h hs ht h6)
  left
  unfold shHex
  omega

def shRows (m : ℕ) (p : ℤ × ℤ) : Prop :=
  -1 ≤ p.2 ∧ p.2 ≤ 1 ∧ 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.1 + p.2 ∧ p.1 + p.2 < m

lemma sh_zero (m : ℕ) (p : ℤ × ℤ) :
    p ∈ seedGrowth m 0 ↔ p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 < m := by
  rw [seedGrowth]
  constructor
  · rintro ⟨j,hj,rfl⟩
    dsimp
    omega
  · rintro ⟨h,h1,h2⟩
    exact ⟨p.1.toNat, by omega, Prod.ext (by dsimp; omega) h⟩

lemma sh_one_bound (m : ℕ) (p d e : ℤ × ℤ)
    (hd : d ∈ axialDirs) (he : e ∈ axialDirs) (hne : d ≠ e)
    (h1 : p+d ∈ seedGrowth m 0) (h2 : p+e ∈ seedGrowth m 0) : shRows m p := by
  rw [sh_dirs] at hd he
  rw [sh_zero] at h1 h2
  unfold shRows
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact False.elim (hne rfl) | simp only [Prod.fst_add, Prod.snd_add] at h1 h2; omega

lemma sh_one (m : ℕ) (p : ℤ × ℤ) : p ∈ seedGrowth m 1 ↔ shRows m p := by
  rw [seedGrowth, sh_grow]
  constructor
  · rintro (h | ⟨d,hd,e,he,hn,h1,h2⟩)
    · rw [sh_zero] at h
      unfold shRows
      omega
    · exact sh_one_bound _ _ _ _ hd he hn h1 h2
  · unfold shRows
    intro h
    simp only [sh_zero, sh_dirs, Prod.fst_add, Prod.snd_add]
    by_cases h0 : p.2 = 0
    · left; omega
    right
    by_cases h1 : p.2 = 1
    · exact ⟨(0,-1), by decide, (1,-1), by decide, by decide, by dsimp; omega⟩
    · exact ⟨(0,1), by decide, (-1,1), by decide, by decide, by dsimp; omega⟩

def shShape (m n : ℕ) (p : ℤ × ℤ) : Prop :=
  shHex (n+1) (m-1+2*(n : ℤ)) (p.1-p.2+n) (p.1+2*p.2+n)

lemma sh_shape_add (m n : ℕ) (p d : ℤ × ℤ) :
    shShape m n (p+d) ↔
    shPlus (n+1) (m-1+2*(n : ℤ)) (p.1-p.2+n) (p.1+2*p.2+n) d := by
  simp only [shShape, shPlus, Prod.fst_add, Prod.snd_add]
  ring_nf

lemma sh_shape_succ (m n : ℕ) (p : ℤ × ℤ) :
    shShape m (n+1) p ↔
    shHex (n+1+1) (m-1+2*(n : ℤ)+2) (p.1-p.2+n+1) (p.1+2*p.2+n+1) := by
  unfold shShape
  push_cast
  ring_nf

lemma sh_next_bound {m n : ℕ} (h : ∀ p ∈ seedGrowth m n, shShape m n p)
    (p : ℤ × ℤ) (hp : p ∈ seedGrowth m (n+1)) : shShape m (n+1) p := by
  rw [seedGrowth, sh_grow] at hp
  rw [sh_shape_succ]
  apply sh_expand
  rcases hp with hold | ⟨d,hd,e,he,hn,h1,h2⟩
  · exact Or.inl (h _ hold)
  · exact Or.inr ⟨d,hd,e,he,hn,(sh_shape_add _ _ _ _).mp (h _ h1),
      (sh_shape_add _ _ _ _).mp (h _ h2)⟩

-- For at most five seeds the step-two hexagon has only the five rows from -2 to 2.
lemma sh_two_fill (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5) (p : ℤ × ℤ)
    (hp : shShape m 2 p) : p ∈ seedGrowth m 2 := by
  simp only [shShape, shHex, Nat.cast_ofNat] at hp
  rw [seedGrowth, sh_grow]
  simp only [sh_one, shRows, sh_dirs, Prod.fst_add, Prod.snd_add]
  by_cases h0 : p.2 = 0
  · left; omega
  by_cases hm2 : p.2 = -2
  · right; exact ⟨(0,1), by decide, (-1,1), by decide, by decide, by dsimp; omega⟩
  by_cases hp2 : p.2 = 2
  · right; exact ⟨(0,-1), by decide, (1,-1), by decide, by decide, by dsimp; omega⟩
  by_cases hm1 : p.2 = -1
  · by_cases hl : p.1 = 0
    · right; exact ⟨(1,0), by decide, (0,1), by decide, by decide, by dsimp; omega⟩
    by_cases hr : p.1 = m
    · right; exact ⟨(-1,0), by decide, (-1,1), by decide, by decide, by dsimp; omega⟩
    left; omega
  by_cases hl : p.1 = -1
  · right; exact ⟨(1,0), by decide, (1,-1), by decide, by decide, by dsimp; omega⟩
  by_cases hr : p.1 = (m : ℤ)-1
  · right; exact ⟨(-1,0), by decide, (0,-1), by decide, by decide, by dsimp; omega⟩
  left; omega

lemma sh_shape (m n : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5) (hn : 2 ≤ n)
    (p : ℤ × ℤ) : p ∈ seedGrowth m n ↔ shShape m n p := by
  induction n, hn using Nat.le_induction generalizing p with
  | base =>
    refine ⟨sh_next_bound (n := 1) ?_ p, sh_two_fill m hm hm' p⟩
    intro q hq
    rw [sh_one] at hq
    simp only [shShape, shHex, Nat.cast_one]
    unfold shRows at hq
    omega
  | succ n hn ih =>
    refine ⟨sh_next_bound (fun q => (ih q).mp) p, ?_⟩
    rw [sh_shape_succ, seedGrowth, sh_grow]
    intro h
    rcases sh_fill (by omega) (by omega) h with hold | ⟨d,hd,e,he,hne,h1,h2⟩
    · exact Or.inl ((ih p).mpr hold)
    · exact Or.inr ⟨d,hd,e,he,hne,(ih _).mpr ((sh_shape_add _ _ _ _).mpr h1),
        (ih _).mpr ((sh_shape_add _ _ _ _).mpr h2)⟩

def shRow (y x : ℤ) (k : ℕ) : Set (ℤ × ℤ) :=
  (fun j : ℕ => (x+j,y)) '' Set.Iio k

lemma sh_row_mem (y x : ℤ) (k : ℕ) (p : ℤ × ℤ) :
    p ∈ shRow y x k ↔ p.2 = y ∧ x ≤ p.1 ∧ p.1 < x+k := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    change j < k at hj
    dsimp; omega
  · rintro ⟨h,h1,h2⟩
    exact ⟨(p.1-x).toNat, show (p.1-x).toNat < k by omega, Prod.ext (by dsimp; omega) h.symm⟩

lemma sh_row_size (y x : ℤ) (k : ℕ) : (shRow y x k).ncard = k := by
  unfold shRow
  rw [Set.ncard_image_of_injective, Set.ncard_Iio_nat]
  intro i j h
  simpa using h

lemma sh_row_fin (y x : ℤ) (k : ℕ) : (shRow y x k).Finite :=
  (Set.finite_Iio k).image _

lemma sh_count_zero (m : ℕ) : sCount m 0 = m := by
  have h : seedGrowth m 0 = shRow 0 0 m := by
    ext p
    simp only [sh_zero, sh_row_mem, zero_add]
  rw [sCount, h, sh_row_size]

lemma sh_count_one (m : ℕ) (hm : 2 ≤ m) : sCount m 1 = 3*m-2 := by
  have h : seedGrowth m 1 = shRow 0 0 m ∪ (shRow 1 0 (m-1) ∪ shRow (-1) 1 (m-1)) := by
    ext p
    simp only [sh_one, shRows, Set.mem_union, sh_row_mem]
    omega
  have h1 : Disjoint (shRow 1 0 (m-1)) (shRow (-1) 1 (m-1)) := by
    rw [Set.disjoint_left]
    intro p
    simp only [sh_row_mem]
    omega
  have h2 : Disjoint (shRow 0 0 m) (shRow 1 0 (m-1) ∪ shRow (-1) 1 (m-1)) := by
    rw [Set.disjoint_left]
    intro p
    simp only [Set.mem_union, sh_row_mem]
    omega
  rw [sCount, h, Set.ncard_union_eq h2 (sh_row_fin _ _ _)
    ((sh_row_fin _ _ _).union (sh_row_fin _ _ _)),
    Set.ncard_union_eq h1 (sh_row_fin _ _ _) (sh_row_fin _ _ _)]
  simp only [sh_row_size]
  omega

def shSquare (L : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 ≤ L ∧ p.2 ≤ L ∧ p.1 % 3 = p.2 % 3}

def shCorner (n : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1+p.2 ≤ n ∧ p.1 % 3 = p.2 % 3}

def shFar (L n : ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ shSquare L ∧ 2*L ≤ p.1+p.2+n}

def shBody (L n : ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ shSquare L ∧ n < p.1+p.2 ∧ p.1+p.2+n < 2*L}

-- Translate the shear into the nonnegative square. The coordinates agree modulo three.
def shT (n : ℕ) (p : ℤ × ℤ) : ℕ × ℕ :=
  ((p.1-p.2+n).toNat, (p.1+2*p.2+n).toNat)

lemma sh_body_count (m n : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5) (hn : 2 ≤ n) :
    sCount m n = (shBody (m-1+2*n) n).ncard := by
  unfold sCount
  apply Set.ncard_congr (fun p _ => shT n p)
  · intro p hp
    rw [sh_shape m n hm hm' hn] at hp
    unfold shShape shHex at hp
    simp only [shBody, shSquare, Set.mem_ofPred_eq, shT]
    omega
  · intro p q hp hq he
    rw [sh_shape m n hm hm' hn] at hp hq
    unfold shShape shHex at hp hq
    simp only [shT, Prod.mk.injEq] at he
    exact Prod.ext (by omega) (by omega)
  · rintro ⟨u,v⟩ h
    simp only [shBody, shSquare, Set.mem_ofPred_eq] at h
    let y : ℤ := ((v : ℤ)-u)/3
    have hy : (v : ℤ)-u = 3*y := by unfold y; omega
    refine ⟨((u : ℤ)+y-n,y), ?_, ?_⟩
    · rw [sh_shape m n hm hm' hn]
      simp only [shShape, shHex]
      omega
    · simp only [shT, Prod.mk.injEq]
      omega

lemma sh_finite_sq (L : ℕ) : (shSquare L).Finite := by
  apply ((Set.finite_Iic L).prod (Set.finite_Iic L)).subset
  exact fun _ h => ⟨h.1,h.2.1⟩

lemma sh_finite_c (n : ℕ) : (shCorner n).Finite := by
  apply (sh_finite_sq n).subset
  intro p
  simp only [shCorner, shSquare, Set.mem_ofPred_eq]
  omega

lemma sh_reflect (L n : ℕ) (h : n < L) :
    (shFar L n).ncard = (shCorner n).ncard := by
  apply Set.ncard_congr (fun p _ => (L-p.1,L-p.2))
  · intro p hp
    simp only [shFar, shSquare, shCorner, Set.mem_ofPred_eq] at hp ⊢
    omega
  · intro p q hp hq he
    simp only [shFar, shSquare, Set.mem_ofPred_eq, Prod.mk.injEq] at hp hq he
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    refine ⟨(L-p.1,L-p.2), ?_, ?_⟩
    · simp only [shFar, shSquare, shCorner, Set.mem_ofPred_eq] at hp ⊢
      omega
    · simp only [shCorner, Set.mem_ofPred_eq] at hp
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)

-- The two omitted corners are disjoint and related by central reflection.
lemma sh_partition (L n : ℕ) (h : n < L) :
    (shSquare L).ncard = (shBody L n).ncard + 2 * (shCorner n).ncard := by
  have hpart : shSquare L = shBody L n ∪ (shCorner n ∪ shFar L n) := by
    ext p
    simp only [shFar, shBody, shCorner, shSquare, Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hd : Disjoint (shBody L n) (shCorner n ∪ shFar L n) := by
    rw [Set.disjoint_left]
    intro p
    simp only [shFar, shBody, shCorner, Set.mem_ofPred_eq, Set.mem_union]
    omega
  have hd' : Disjoint (shCorner n) (shFar L n) := by
    rw [Set.disjoint_left]
    intro p
    simp only [shFar, shCorner, Set.mem_ofPred_eq]
    omega
  have fb : (shBody L n).Finite := (sh_finite_sq L).subset fun _ hp => hp.1
  have ff : (shFar L n).Finite := (sh_finite_sq L).subset fun _ hp => hp.1
  rw [hpart, Set.ncard_union_eq hd fb ((sh_finite_c n).union ff),
    Set.ncard_union_eq hd' (sh_finite_c n) ff, sh_reflect L n h, two_mul]

def shPart (s : Set (ℕ × ℕ)) (r : ℕ) : Set (ℕ × ℕ) :=
  {p | p ∈ s ∧ p.1 % 3 = r}

lemma sh_split (s : Set (ℕ × ℕ)) (hf : s.Finite) :
    s.ncard = (shPart s 0).ncard + (shPart s 1).ncard + (shPart s 2).ncard := by
  have f (r : ℕ) : (shPart s r).Finite := hf.subset (fun _ h => h.1)
  have h : s = shPart s 0 ∪ shPart s 1 ∪ shPart s 2 := by
    ext p
    simp only [Set.mem_union, shPart, Set.mem_ofPred_eq]
    by_cases hp : p ∈ s
    · simp only [hp, true_and, true_iff]
      omega
    · simp [hp]
  have d : Disjoint (shPart s 0) (shPart s 1) := by
    rw [Set.disjoint_left]
    intro p
    simp only [shPart, Set.mem_ofPred_eq]
    omega
  have e : Disjoint (shPart s 0 ∪ shPart s 1) (shPart s 2) := by
    rw [Set.disjoint_left]
    intro p
    simp only [Set.mem_union, shPart, Set.mem_ofPred_eq]
    omega
  exact (congrArg Set.ncard h).trans (by
    rw [Set.ncard_union_eq e ((f 0).union (f 1)) (f 2), Set.ncard_union_eq d (f 0) (f 1)])

-- For a common residue r, dividing out 3 leaves a square of side Q or a triangle of side K.
def shQ (L r : ℕ) := (L+3-r)/3
def shK (n r : ℕ) := (n+3-2*r)/3

lemma sh_sq_part (L r : ℕ) (hr : r < 3) :
    (shPart (shSquare L) r).ncard = shQ L r ^ 2 := by
  let t := Set.Iio (shQ L r)
  have heq : (t ×ˢ t).ncard = shQ L r ^ 2 := by
    rw [Set.ncard_prod, Set.ncard_Iio_nat, sq]
  refine Eq.trans ?_ heq
  apply Set.ncard_congr (fun p _ => (p.1/3,p.2/3))
  · intro p hp
    simp only [t, shQ, shPart, shSquare, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iio] at hp ⊢
    omega
  · intro p q hp hq he
    simp only [shPart, shSquare, Set.mem_ofPred_eq, Prod.mk.injEq] at hp hq he
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    refine ⟨(3*p.1+r,3*p.2+r), ?_, ?_⟩
    · simp only [t, shQ, shPart, shSquare, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Iio] at hp ⊢
      omega
    · exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def shTri (k : ℕ) : Set (ℕ × ℕ) := {p | p.1+p.2 < k}

lemma sh_tri_count (k : ℕ) : 2 * (shTri k).ncard = k * (k+1) := by
  induction k with
  | zero =>
    have he : shTri 0 = ∅ := by ext; simp [shTri]
    simp [he]
  | succ k ih =>
    let line : Set (ℕ × ℕ) := {p | p.1+p.2 = k}
    have hc : line.ncard = k+1 := by
      rw [← Set.ncard_Iio_nat (k+1)]
      apply Set.ncard_congr (fun p _ => p.1)
      · intro p hp
        change p.1+p.2 = k at hp
        change p.1 < k+1
        omega
      · intro p q hp hq he
        simp only [line, Set.mem_ofPred_eq] at hp hq
        exact Prod.ext he (by omega)
      · intro j hj
        change j < k+1 at hj
        exact ⟨(j,k-j), show j+(k-j) = k by omega, rfl⟩
    have hf : (shTri k).Finite := by
      apply ((Set.finite_Iio k).prod (Set.finite_Iio k)).subset
      intro p hp
      change p.1+p.2 < k at hp
      exact ⟨show p.1 < k by omega, show p.2 < k by omega⟩
    have he : shTri (k+1) = shTri k ∪ line := by
      ext p
      simp only [shTri, line, Set.mem_union, Set.mem_ofPred_eq]
      omega
    have hd : Disjoint (shTri k) line := by
      rw [Set.disjoint_left]
      intro p
      simp only [shTri, line, Set.mem_ofPred_eq]
      omega
    rw [he, Set.ncard_union_eq hd hf (Set.finite_of_ncard_ne_zero (by omega)),
      hc, mul_add, ih]
    ring

lemma sh_c_part (n r : ℕ) (hr : r < 3) :
    2 * (shPart (shCorner n) r).ncard = shK n r * (shK n r + 1) := by
  rw [← sh_tri_count]
  congr 1
  apply Set.ncard_congr (fun p _ => (p.1/3,p.2/3))
  · intro p hp
    simp only [shTri, shK, shPart, shCorner, Set.mem_ofPred_eq] at hp ⊢
    omega
  · intro p q hp hq he
    simp only [shPart, shCorner, Set.mem_ofPred_eq, Prod.mk.injEq] at hp hq he
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    refine ⟨(3*p.1+r,3*p.2+r), ?_, ?_⟩
    · simp only [shTri, shK, shPart, shCorner, Set.mem_ofPred_eq] at hp ⊢
      omega
    · exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def shSquares (L : ℕ) := shQ L 0 ^ 2 + shQ L 1 ^ 2 + shQ L 2 ^ 2
def shCorners (n : ℕ) :=
  shK n 0 * (shK n 0 + 1) + shK n 1 * (shK n 1 + 1) + shK n 2 * (shK n 2 + 1)

lemma sh_counts (L n : ℕ) (h : n < L) :
    (shBody L n).ncard + shCorners n = shSquares L := by
  have eq := sh_partition L n h
  rw [sh_split _ (sh_finite_sq L), sh_sq_part L 0 (by decide), sh_sq_part L 1 (by decide),
      sh_sq_part L 2 (by decide), sh_split _ (sh_finite_c n), mul_add, mul_add,
      sh_c_part n 0 (by decide), sh_c_part n 1 (by decide), sh_c_part n 2 (by decide)] at eq
  exact eq.symm

lemma sh_squares_eval (L : ℕ) :
    3 * shSquares L = (L+1)^2 + if (L+1)%3 = 0 then 0 else 2 := by
  let k := L/3
  have rem : L = 3*k ∨ L = 3*k+1 ∨ L = 3*k+2 := by unfold k; omega
  unfold shSquares
  rcases rem with h|h|h
  · rw [show shQ L 0 = k+1 by unfold shQ; omega,
        show shQ L 1 = k by unfold shQ; omega,
        show shQ L 2 = k by unfold shQ; omega, ite_eq_right (by omega), h]
    ring
  · rw [show shQ L 0 = k+1 by unfold shQ; omega,
        show shQ L 1 = k+1 by unfold shQ; omega,
        show shQ L 2 = k by unfold shQ; omega, ite_eq_right (by omega), h]
    ring
  · rw [show shQ L 0 = k+1 by unfold shQ; omega,
        show shQ L 1 = k+1 by unfold shQ; omega,
        show shQ L 2 = k+1 by unfold shQ; omega, ite_eq_left (by omega), h]
    ring

lemma sh_corners_eval (n : ℕ) (hn : 2 ≤ n) :
    3 * shCorners n = n^2 + 3*n + if n%3 = 0 then 6 else 2 := by
  let k := n/3
  have rem : n = 3*k ∨ n = 3*k+1 ∨ n = 3*k+2 := by unfold k; omega
  unfold shCorners
  rcases rem with h|h|h
  · obtain ⟨j,hj⟩ : ∃ j, n = 3*j+3 := ⟨k-1, by omega⟩
    rw [show shK n 0 = j+2 by unfold shK; omega,
        show shK n 1 = j+1 by unfold shK; omega,
        show shK n 2 = j by unfold shK; omega, ite_eq_left (by omega), hj]
    ring
  · rw [show shK n 0 = k+1 by unfold shK; omega,
        show shK n 1 = k by unfold shK; omega,
        show shK n 2 = k by unfold shK; omega, ite_eq_right (by omega), h]
    ring
  · rw [show shK n 0 = k+1 by unfold shK; omega,
        show shK n 1 = k+1 by unfold shK; omega,
        show shK n 2 = k by unfold shK; omega, ite_eq_right (by omega), h]
    ring

-- Keep the count integral until specializing to the target formulas.
lemma sh_common (m n : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 5) (hn : 2 ≤ n) :
    3*sCount m n + 3*n + (if n%3 = 0 then 6 else 2) =
    3*n^2 + 4*m*n + m^2 + (if (m+2*n)%3 = 0 then 0 else 2) := by
  have h := congrArg (fun t : ℕ => 3*t) (sh_counts (m-1+2*n) n (by omega))
  rw [mul_add, sh_corners_eval n hn, sh_squares_eval, ← sh_body_count m n hm hm' hn,
    show m-1+2*n+1 = m+2*n by omega, show (m+2*n)^2 = 4*n^2+4*m*n+m^2 by ring] at h
  omega

lemma sh_two_count (n : ℕ) (hn : 1 ≤ n) :
    (sCount 2 n : ℚ) = (3*(n : ℚ)^2 + 5*n + shannonC (n%3))/3 := by
  by_cases h : n = 1
  · subst n
    rw [sh_count_one 2 (by decide)]
    norm_num [shannonC]
  have hs := sh_common 2 n (by decide) (by decide) (by omega)
  have hk : 3*sCount 2 n = 3*n^2 + 5*n + (if n%3 = 0 then 0 else if n%3 = 1 then 4 else 2) := by
    split_ifs at hs ⊢ <;> omega
  apply (eq_div_iff (by norm_num : (3:ℚ) ≠ 0)).mpr
  rw [mul_comm]
  unfold shannonC
  split_ifs at hk ⊢ <;> exact_mod_cast hk

lemma sh_three_count (n : ℕ) :
    (sCount 3 n : ℤ) = (n : ℤ)^2 + 3*n + (if 0 < n ∧ 3 ∣ n then 1 else 3) := by
  by_cases hn : 2 ≤ n
  · have hs := sh_common 3 n (by decide) (by decide) hn
    have hk : sCount 3 n = n^2 + 3*n + (if 0 < n ∧ 3 ∣ n then 1 else 3) := by
      split_ifs at hs ⊢ <;> omega
    split_ifs at hk ⊢ <;> exact_mod_cast hk
  · interval_cases n
    · rw [sh_count_zero]; norm_num
    · rw [sh_count_one 3 (by decide)]; norm_num

lemma sh_four_count (n : ℕ) :
    (sCount 4 n : ℚ) = (3*(n : ℚ)^2 + 13*n + 12 + 2*((n%3 : ℕ) : ℚ))/3 := by
  by_cases hn : 2 ≤ n
  · have hs := sh_common 4 n (by decide) (by decide) hn
    have hk : 3*sCount 4 n = 3*n^2 + 13*n + 12 + 2*(n%3) := by
      split_ifs at hs ⊢ <;> omega
    apply (eq_div_iff (by norm_num : (3:ℚ) ≠ 0)).mpr
    rw [mul_comm]
    exact_mod_cast hk
  · interval_cases n
    · rw [sh_count_zero]; norm_num
    · rw [sh_count_one 4 (by decide)]; norm_num

lemma sh_five_count (n : ℕ) (hn : 2 ≤ n) :
    (sCount 5 n : ℚ) =
    (3*(n : ℚ)^2 + 17*n + 25 - 2*(((n-1)%3 : ℕ) : ℚ))/3 := by
  have hs := sh_common 5 n (by decide) (by decide) hn
  have hk : 3*sCount 5 n + 2*((n-1)%3) = 3*n^2 + 17*n + 25 := by
    split_ifs at hs <;> omega
  apply (eq_div_iff (by norm_num : (3:ℚ) ≠ 0)).mpr
  rw [mul_comm, eq_sub_iff_add_eq]
  exact_mod_cast hk

lemma sh_diff (n : ℕ) (hn : 2 ≤ n) :
    (sCount 5 n : ℚ) = (sCount 2 n : ℚ) + 4*n + 7 := by
  have h2 := sh_common 2 n (by decide) (by decide) hn
  have h5 := sh_common 5 n (by decide) (by decide) hn
  have hk : sCount 5 n = sCount 2 n + 4*n + 7 := by
    split_ifs at h2 h5 <;> omega
  exact_mod_cast hk

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, sh_three_count, sh_four_count, sh_count_zero 5,
    sh_count_one 5 (by decide), sh_five_count⟩
  intro a b hab n
  rw [sh_circle hab, Set.ncard_image_of_injective _ (shMap_inj hab)]
  exact ⟨rfl, sh_two_count n, sh_diff n⟩
