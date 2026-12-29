import R5HighRootGraph
import R5HighPayTerminal

/-! 跨层第一切使用原始全部签发池。只有零名候选使用同层子池。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WInternal R5WCode R5WBranches R5WFreeze R5HighCuts
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B K : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {m : Nat} {D : Decoder m} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  [LinearOrder A] [LinearOrder B] [LinearOrder K]

namespace Request
variable (X : Request R H D d A₀)

def cut (x : Old V) := firstIndex H ((rows R X.names).clear x)

def raw (k : Keys V K) : Fibre H K (O H) :=
  ⟨(R5WCrossStep.origin R X.names X.ad).stock,fun x => label R H x (X.cut x),
    fun x => k.value x (X.cut x),(R5WCrossSize.rank R X.names X.r).size⟩

def inputs : Inputs H :=
  ⟨slots R X.names,R5WCrossSize.rank R X.names X.r,A₀,X.h,X.F,X.adm⟩

variable (k : Keys V K)

theorem signed {x r : Old V} {a : O H} (c : R5WCrossStep.Child R H a r x) :
    (X.raw k).name x = ↑a :=
  R5WCrossStep.first_label R c (fun _ _ l _ a => init R X.names l a)

theorem enroll {x r g : Old V} {a : O H} {i : Num V}
    (pos : zero H < a) (t : Issued H a g) (dom : Graph.OnDomain (part V) g (NatPlus.wObj H))
    (atG : At H g i r) (c : R5WCrossStep.Child R H a r x) :
    (X.raw k).member x ∧ (X.raw k).name x = ↑a :=
  ⟨⟨a,r,.inr ⟨pos,g,t,dom,i,atG⟩,c⟩,X.signed k c⟩

theorem floor {x : Old V} (m : (X.raw k).member x) : ↑(zero H) ≤ (X.raw k).name x := by
  obtain ⟨a,r,_,c⟩ := m
  rw [X.signed k c]
  exact WithBot.coe_le_coe.mpr (HeadClock.zero_le H a)

variable {ord : R5WKeys.TextOrder R H A} {P : R5WKeys.Parts H A B}

theorem candidate (s : R5WKeys.Checked R D) (c : R5WKeys.Complete R ord P)
    (r : R5WKeys.Reads R P k) :
    let Z := X.raw k
    let Q := X.inputs
    letI := numOrder H
    letI := numBot (H := H) Q.h
    ∃ y, Z.candidate Q.D ↑(zero H) y := by
  intro Z Q
  obtain ⟨y,ok,t,lt⟩ := X.seed
  have posts (i) : Z.member (y i) ∧ Z.name (y i) = ↑(zero H) := by
    obtain ⟨j,b⟩ := R5WCrossStep.ticket R X.src X.mem (t i)
    exact ⟨⟨_,_,.inl ⟨rfl,j,rfl⟩,b⟩,X.signed k b⟩
  have step (i j) (l : smallLt H i j) : Z.key (y j) < Z.key (y i) := by
    obtain ⟨a,b,ea,eb,e⟩ := lt i j l
    obtain ⟨u,g,p,h,v⟩ := R5WKeys.ticket_origin X.src X.mem (ea ▸ t j : Ticket R H X.u (numeral H a))
    obtain ⟨w,f,q,o,z⟩ := R5WKeys.ticket_origin X.src X.mem (eb ▸ t i : Ticket R H X.u (numeral H b))
    rw [ea,eb]
    change k.value _ (firstIndex H _) < k.value _ (firstIndex H _)
    rw [init R X.names h v,init R X.names o z]
    exact (R5WKeys.mixed_iff s u w c r).mpr e
  letI := numOrder H
  letI := numBot (H := H) Q.h
  exact ⟨y,by rw [Q.adm]; exact ok,posts,fun {i j} l => step i j l⟩

end Request
end
end R5HighRoot
