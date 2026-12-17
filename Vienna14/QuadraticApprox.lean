module
public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Vienna14
open Filter Asymptotics
open scoped Topology BigOperators

def quadraticApprox {E : Type*} [Add E] [SMul ℝ E] (a b c : E) (t : ℝ) : E :=
  a + t • b + t^2 • c

def HasQuadraticApprox {E : Type*} [SeminormedAddCommGroup E] [SMul ℝ E]
    (f : ℝ → E) (a b c : E) : Prop :=
  (fun t => f t - quadraticApprox a b c t) =o[𝓝 0] (fun t : ℝ => t^2)

namespace HasQuadraticApprox
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem const (a : E) : HasQuadraticApprox (fun _ => a) a 0 0 := by
  simp [HasQuadraticApprox, quadraticApprox]

theorem add {f g : ℝ → E} {a b c d e h : E}
    (hf : HasQuadraticApprox f a b c) (hg : HasQuadraticApprox g d e h) :
    HasQuadraticApprox (fun t => f t + g t) (a+d) (b+e) (c+h) := by
  have hp := Asymptotics.IsLittleO.add
    (show (fun t => f t - quadraticApprox a b c t) =o[𝓝 0] _ from hf)
    (show (fun t => g t - quadraticApprox d e h t) =o[𝓝 0] _ from hg)
  refine hp.congr_left fun t => ?_
  dsimp [quadraticApprox]
  simp only [smul_add]
  abel

theorem map {f : ℝ → E} {a b c : E} (hf : HasQuadraticApprox f a b c)
    (L : E →L[ℝ] F) :
    HasQuadraticApprox (fun t => L (f t)) (L a) (L b) (L c) := by
  have hp := (L.isBigO_comp (fun t => f t - quadraticApprox a b c t) (𝓝 0)).trans_isLittleO hf
  simpa only [HasQuadraticApprox, quadraticApprox, map_sub, map_add, map_smul] using hp

theorem sub {f g : ℝ → E} {a b c d e h : E}
    (hf : HasQuadraticApprox f a b c) (hg : HasQuadraticApprox g d e h) :
    HasQuadraticApprox (fun t => f t - g t) (a-d) (b-e) (c-h) := by
  have hp := Asymptotics.IsLittleO.sub
    (show (fun t => f t - quadraticApprox a b c t) =o[𝓝 0] _ from hf)
    (show (fun t => g t - quadraticApprox d e h t) =o[𝓝 0] _ from hg)
  refine hp.congr_left fun t => ?_
  simp only [quadraticApprox, smul_sub]
  abel

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) (a b c : ι → E)
    (h : ∀ i ∈ s, HasQuadraticApprox (f i) (a i) (b i) (c i)) :
    HasQuadraticApprox (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i)
      (∑ i ∈ s, c i) := by
  have hp := Asymptotics.IsLittleO.sum (s := s) (A := fun i t => f i t -
    quadraticApprox (a i) (b i) (c i) t) (fun i hi => h i hi)
  refine hp.congr_left fun t => ?_
  simp [quadraticApprox, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]

theorem isBigO_one {f : ℝ → E} {a b c : E} (h : HasQuadraticApprox f a b c) :
    f =O[𝓝 0] (fun _ => (1 : ℝ)) := by
  have hpoly : Continuous (quadraticApprox a b c) := by
    unfold quadraticApprox
    exact (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_id.pow 2).smul continuous_const)
  have hp : quadraticApprox a b c =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto hpoly.continuousAt one_ne_zero
  have ht : (fun t : ℝ => t^2) =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto ((continuous_id.pow 2).continuousAt (x := (0 : ℝ))) one_ne_zero
  have he := (show (fun t => f t - quadraticApprox a b c t) =o[𝓝 0] _ from h).isBigO.trans ht
  exact (he.add hp).congr_left fun t => sub_add_cancel _ _

theorem mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} {a b c d e v : A}
    (hf : HasQuadraticApprox f a b c) (hg : HasQuadraticApprox g d e v) :
    HasQuadraticApprox (fun t => f t * g t) (a*d) (a*e+b*d) (a*v+b*e+c*d) := by
  let p := quadraticApprox a b c
  let q := quadraticApprox d e v
  have ha := (show (fun t => f t - p t) =o[𝓝 0] _ from hf).mul_isBigO hg.isBigO_one
  have hp : HasQuadraticApprox p a b c := by simp [HasQuadraticApprox, p]
  have hb := hp.isBigO_one.mul_isLittleO (show (fun t => g t - q t) =o[𝓝 0] _ from hg)
  have h3 := (Asymptotics.isLittleO_pow_pow (by decide : 2 < 3) :
    (fun t : ℝ => t^3) =o[𝓝 0] (fun t : ℝ => t^2)).smul_isBigO
      (isBigO_const_one (b*v+c*e) (𝓝 (0 : ℝ)) (F := ℝ))
  have h4 := (Asymptotics.isLittleO_pow_pow (by decide : 2 < 4) :
    (fun t : ℝ => t^4) =o[𝓝 0] (fun t : ℝ => t^2)).smul_isBigO
      (isBigO_const_one (c*v) (𝓝 (0 : ℝ)) (F := ℝ))
  simp only [smul_eq_mul, mul_one, one_mul] at ha hb h3 h4
  refine (((ha.add hb).add h3).add h4).congr_left fun t => ?_
  dsimp [p, q, quadraticApprox]
  simp only [Algebra.smul_def, map_pow]
  ring

end HasQuadraticApprox
end Vienna14
#print axioms Vienna14.HasQuadraticApprox.mul

