import R5WRenderCopy
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges R5WKeys Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B] [LinearOrder K]
variable {R} {x y f : Old V} {a b i z k j : Num V} {d : TextOrder R H A}
  {m : ℕ} {D : R5WCode.Decoder m} (laws : Laws R D) (sound : Sound R D)
  (load : Load R H y z f) (cp : Copy R H x y (originAt R H y))
  (v : Valid R H y a) (lay : ∀ j, Layout R z k j a)
  (mov : Raised R (originAt R H y) (originAt R H x) a b)
  (cap : ∀ j < len R (head R z), stored R z j ≤ phys R z)
include cp lay mov load

theorem low_eq (d : TextOrder R H A) : lowRow R d (x,.node b) = lowRow R d (y,.cut k) := by
  funext j
  by_cases p : R.zero < j
  · have e := (lay j).2.2.2 p
    have h : existsBelow R H (x,.node b) j ↔ existsBelow R H (y,.cut k) j := by
      simp only [existsBelow,has,address_eq R load,← mov.2.1,e.1]
    rw [lowRow,lowRow]
    by_cases l : existsBelow R H (x,.node b) j
    · rw [if_pos l,if_pos (h.mp l)]
      have q : j < len R a := by rw [mov.2.1];exact l.2
      simp only [lower,address_eq R load,← e.2 q,twin_weight cp (mov.2.2 _ q).1]
    rw [if_neg l,if_neg (mt h.mpr l)]
  rw [lowRow,lowRow,if_neg fun l => p l.1,if_neg fun l => p l.1]

include laws v cap sound
theorem top_eq (d : TextOrder R H A) : topRow R d (x,.node b) = topRow R d (y,.cut k) := by
  funext j
  have l := (lay j).1
  have t := mov.2.2 _ l
  have e := (lay j).2.1
  have h : existsAt R H (x,.node b) j ↔ existsAt R H (y,.cut k) j := by
    simp only [existsAt,lengthAt,address_eq R load,title,← t.2.1];exact e
  rw [topRow,topRow]
  by_cases live : existsAt R H (x,.node b) j
  case neg => rw [if_neg live,if_neg (mt h.mpr live)]
  rw [if_pos live,if_pos (h.mp live)]
  have f : j < len R (get R a R.zero) := by rw [t.2.1];exact live
  have slot := (lay j).2.2.1 f
  have hi := cap _ (e.mp f)
  have used := (nested laws v l f).1
  obtain ⟨u,w⟩ := t.2.2 j f
  rw [slot] at u w used
  have q : stored R z (R5WInternal.add R k j) ≤ originAt R H y := by
    rw [originAt,address_eq R load];exact hi
  obtain ⟨c,r,eq,m⟩ := used.resolve_left q.not_gt
  have label : consult R H y (R5WInternal.add R k j) c := ⟨_,_,load,r,⟨e.mp f,eq.symm⟩,(Load.slot R load).mp m⟩
  have p : parent R H y (R5WInternal.add R k j) = c := by rw [parent,(label_iff R).mpr label];rfl
  have dy := (sameNumber cp u).1
  rw [ink_eq R (show remembered R H y _ c from ⟨r,eq,m⟩)] at dy
  have zero := u.1.symm.trans ((sound _ _).2.2.2.2.mp q)
  simp only [distance,colour,upper,atCell,title,gap,zero,← dy,p,twin_weight cp w,address_eq R load,rise]

theorem image (strict : StrictMonoOn (lookup R H x) (used R H x)) (s : Scale R d K)
    (names : BareRun.Named H) :
    (code laws sound strict s names).image b (↑(s.value (y,.cut k))) := by
  have vb := twin_valid cp v mov.1
  refine ⟨vb,?_⟩
  change nodeKey s x b = _
  have l := (lay R.zero).1.trans_eq mov.2.1
  rw [nodeKey,if_pos (show alive R H x b from ⟨vb,l⟩),WithBot.coe_eq_coe,s.eq]
  exact ⟨top_eq laws sound load cp v lay mov cap d,low_eq load cp lay mov d⟩
end
end R5WRender
