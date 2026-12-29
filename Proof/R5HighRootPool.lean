import R5HighRootPick

/-! 按实际地址构造闭池，先取跨层大小，再取清根比较下的最小坏列。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5HighRoot
open R5WInternal R5WCode R5WBlocks R5WPool OneY.PairPTO.ACA Second R5WDescent R5WSeed Function
open OmegaY.PTO.Gap Thin Reduct Classical R5KProgram R4Forest HeadClock R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical BoundedDef HullTriangle
noncomputable section
variable {U L J : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  {m : Nat} {D : Decoder m} {T : BitTest (good m)} {Q : Extra m}
  {d t : Num V → Num V} {A : Raw (Tests V)}
section
variable [LinearOrder L] [LinearOrder J] {C : Table (Old V) Unit L J} {p : Ranking H}
theorem first_bad (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (mix : NatPlus.Mixed H A)
    (ad : Admissible H (OldInduction.old H ∘ d))
    (desc : letI := numOrder H; ∀ i j, i < j → D.lower (Tests V) (d j) (d i))
    (w : Input H D d C p) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∃ (T : Tails (Num V) (Old V)) (u : Num V → Old V), T.admissible = Admissible H ∧
      T.shift = (PA.numbers A).plus ∧ Best C T p.rank () u ∧
      ∀ {K S : Type} [LinearOrder K] (F : Fibre H K S),
        Children H C F u → ∃ v, Admissible H v ∧
          (∀ i, F.member (v i) ∧ F.name (v i) = ↑(zero H)) ∧ StrictAnti (F.key ∘ v) := by
  letI := numOrder H
  letI := numBot (H := H) h
  obtain ⟨T,adm,shift⟩ := R5WLogic.old_tails names h mix
  obtain ⟨z,cand,_⟩ := initial_closed names h ad desc w.forest w.cover T adm
  obtain ⟨⟨G⟩,r,q⟩ := w.allRoots.compile (C := C) ad w.less p w.order
  obtain ⟨u,best⟩ := pick G names h p r q T adm ⟨z,cand⟩
  refine ⟨T,u,adm,shift,best,?_⟩
  intro K S _ F B
  obtain ⟨v,ok,_⟩ := zero_pool names h B T adm best.valid (best.selected w.size)
  exact ⟨v,by rw [← adm]; exact ok.1,ok.2⟩

end
variable [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))

theorem prices (vl : Constructible Truth.checks (part V)) (names : BareRun.Named H) :
    ∃ p, Priced H R p := by
  have init : Eval V {old} mark (fun _ : Old V => zero H) :=
    eq_mark (x := fun _ => zero H) (y := Prod.snd) (Term.const _) (Term.snd _ _)
  obtain ⟨q,_⟩ := catalogue vl init
  have g := run_graph R names (charge_pr.comp loc_pr)
  refine ⟨⟨_,_,patch_eval g init,patch_eval (run_graph R names Raw.PR.id) (high_eval q),
    patch_injective q⟩,fun i => ⟨patch_at (H := H) (fun z => charge R (loc R z)) (fun _ => zero H) i,patch_at id (high q) i⟩⟩

theorem build (vl : Constructible Truth.checks (part V)) (names : BareRun.Named H) (c : Certified D T)
    (ok : ∀ i, Marked R D (d i)) (w : ∀ i, Decreasing R D (d i))
    (a : ∀ i, (extra D).check R (d i)) : Built R H D d := by
  obtain ⟨K,o,key,q⟩ := key_exists H R D d (fun i => (ok i).2.1) (fun i => (a i).1)
  obtain ⟨p,e⟩ := prices R vl names
  have cmp := outer_realized H R D d q (fun i => (a i).2)
  obtain ⟨F,l,r⟩ := forest R d (pool R d H key p) names c ok w cmp
  obtain ⟨lt⟩ := test_closed R d names (numeric_less H R D d q)
  obtain ⟨le⟩ := test_closed R d names (numeric_priority R d names e)
  obtain ⟨all⟩ := addresses H R d names
  refine ⟨K,o,key,p,q,e,⟨all,lt,le,p.sizeFirst,F,?_⟩,l,r⟩
  intro i j t
  rw [r]
  rw [l] at t
  exact cover H R d i j ((congrFun (congrFun R.less j) _).mp ((num_lt names _ _).mpr t))

end
end R5HighRoot
