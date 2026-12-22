import Slab
noncomputable section
open YangMills Filter Topology
open scoped InnerProductSpace
namespace SpectralTransfer
variable {E : Type} [NormedAddCommGroup E] {H : HilbertSpace}

def jump (d : ℝ) (f : ℝ → E) : ℕ → ℝ → E
  | 0 => f
  | k+1 => fun x => jump d f k (x+d) - jump d f k x

theorem jumpSucc (d : ℝ) (f : ℝ → E) (k : ℕ) (x : ℝ) :
    jump d f (k+1) x = jump d f k (x+d) - jump d f k x := rfl

theorem jumpZero (d : ℝ) (f : ℝ → E) (k : ℕ) (x : ℝ)
    (h : ∀ j : ℕ, j ≤ k → f (x+j*d) = 0) : jump d f k x = 0 := by
  induction k generalizing x with
  | zero => simpa [jump] using h 0 le_rfl
  | succ k ih =>
    rw [jumpSucc,ih (x+d),ih x,sub_zero]
    · exact fun j hj => h j (by omega)
    · intro j hj
      rw [show x+d+j*d = x+↑(j+1)*d by push_cast; ring]
      exact h (j+1) (by omega)

theorem jumpGrow {d x C : ℝ} {f : ℝ → E} {m : ℕ}
    (hc : 0 ≤ C) (h : ∀ y, ‖jump d f m y‖ ≤ C)
    (hs : ∀ j : ℕ, j ≤ m → f (x+j*d) = 0) (j k : ℕ) (hk : k ≤ m) :
    ‖jump d f k (x+j*d)‖ ≤ 2^j * C := by
  induction j generalizing k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul]
    rw [jumpZero d f k x (fun i hi => hs i (hi.trans hk)),norm_zero]
    exact hc
  | succ j ih =>
    rcases hk.eq_or_lt with rfl|hlt
    · exact (h _).trans (le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num)))
    have e := norm_add_le (jump d f (k+1) (x+j*d)) (jump d f k (x+j*d))
    have hm := e.trans (add_le_add (ih _ hlt) (ih _ hlt.le))
    rw [jump,sub_add_cancel] at hm
    rw [Nat.cast_succ,show x+((j:ℝ)+1)*d = x+j*d+d by ring,pow_succ]
    exact hm.trans_eq (by ring)

def SmallJumps (f : ℝ → E) :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (m : ℕ), 0 < m → ∀ d : ℝ, m*|d| ≤ ρ →
    ∀ x, ‖jump d f m x‖ ≤ (1/8:ℝ)^m*C

theorem advanceZero {f : ℝ → E} {ρ C : ℝ}
    (hc : 0 ≤ C) (h : ∀ (m : ℕ), 0 < m → ∀ d : ℝ, m*|d| ≤ ρ →
      ∀ x, ‖jump d f m x‖ ≤ (1/8:ℝ)^m*C)
    (x t : ℝ) (ht : |t| ≤ ρ)
    (hs : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → f (x+u*t) = 0) :
    f (x+2*t) = 0 := by
  have lim : Tendsto (fun m : ℕ => (1/2:ℝ)^m*C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const C
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  have hd : (m:ℝ)*|t/m| ≤ ρ := by
    rw [abs_div,abs_of_pos pm,mul_div_cancel₀ _ pm.ne']
    exact ht
  have e : ∀ j : ℕ, j ≤ m → f (x+j*(t/m)) = 0 := by
    intro j hj
    rw [show j*(t/m) = (j/(m:ℝ))*t by ring]
    exact hs _ ⟨by positivity,(div_le_one pm).mpr (by exact_mod_cast hj)⟩
  have b := jumpGrow (by positivity) (h m hm _ hd) e (2*m) 0 (Nat.zero_le _)
  rw [jump,Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*m*(t/m) = 2*t by field_simp,pow_mul,
    ← mul_assoc,← mul_pow,show (2:ℝ)^2*(1/8) = 1/2 by norm_num] at b
  exact b

theorem propagate {f : ℝ → E} (small : SmallJumps f)
    (h : ∀ᶠ u in 𝓝 (0:ℝ), f u = 0) (x : ℝ) : f x = 0 := by
  obtain ⟨ρ,C,hρ,hc,jumpH⟩ := small
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp h
  let a := min (r/2) ρ
  have ha : 0 < a := lt_min (half_pos hr) hρ
  have step (m : ℕ) (u : ℝ) (hu : |u| ≤ (m+1:ℝ)*a) : f u = 0 := by
    induction m generalizing u with
    | zero =>
      apply hs
      rw [Real.dist_eq,sub_zero]
      simp only [Nat.cast_zero,zero_add,one_mul] at hu
      exact (hu.trans (min_le_left _ _)).trans_lt (by linarith)
    | succ m ih =>
      let y := (m:ℝ)/(m+2)*u
      let t := u/(m+2)
      have hp : 0 < (m:ℝ)+2 := by positivity
      have ht : |t| ≤ a := by
        rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
        rw [Nat.cast_succ] at hu
        exact hu.trans_eq (by ring)
      have hy : |y| ≤ m*a := by
        rw [show y = (m:ℝ)*t by unfold y t; ring,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ m)]
        exact mul_le_mul_of_nonneg_left ht (by positivity)
      rw [show u = y+2*t by unfold y t; field_simp]
      apply advanceZero hc jumpH _ _ (ht.trans (min_le_right _ _))
      intro b hb
      apply ih
      apply (abs_add_le _ _).trans
      rw [abs_mul b,abs_of_nonneg hb.1]
      have := mul_le_of_le_one_left (abs_nonneg t) hb.2
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (|x|/a)
  exact step m x (by linarith [(div_lt_iff₀ ha).mp hm])
#print axioms propagate
end SpectralTransfer
