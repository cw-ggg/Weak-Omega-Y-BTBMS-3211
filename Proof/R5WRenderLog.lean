import R5WRenderScan
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WRender
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WChanges R5WInternal R5WPool R5WBranches R5WFreeze
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) {Γ : Set (Y → U)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r : Old V} {z w i j : Num V} {a b : O H}

open R5WHistory (Listed Attached Reaches Prior Simple Correct)
variable {m : Nat} {A : R5WCode.Decoder m} {d : Num V → Num V} {f : Old V} {p s : Num V}

def Along (q t p i : Num V) := i = t ∨ i < t ∧ p < i ∧ Reaches R q i p

theorem along_def (names : BareRun.Named H) (q t p : Num V) : Def V {nat} (Along R q t p) := by
  have v : Term {nat} (nat (V := V)) := .inl rfl
  have l := R5WFreeze.test_def R names (Raw.PR.id.left.lt Raw.PR.id.right) (z := id) (y := fun _ => t) v (Term.const _)
  have r := R5WFreeze.test_def R names (Raw.PR.id.right.right.lt Raw.PR.id.left) (z := id)
    (y := fun _ => R.pair q p) v (Term.const _)
  have u := R5WFreeze.test_def R names (R5WHistory.reaches_pr Raw.PR.id.right.left Raw.PR.id.left Raw.PR.id.right.right)
    (z := id) (y := fun _ => R.pair q p) v (Term.const _)
  have e := R5WFreeze.test_def R names (Raw.PR.id.left.eq Raw.PR.id.right) (z := id) (y := fun _ => t) v (Term.const _)
  unfold Along
  simpa only [R.left_pair,R.right_pair,id_eq] using e.or (l.and (r.and u))

variable {R}

theorem closest (names : BareRun.Named H) (live : Live F g x) (load : Load R H x z f) (q p : Num V) :
    ∃ i, Along R q (phys R z) p i ∧ (∃ y, Record R H x z i y ∧ Live F g y) ∧
      ∀ j < i, Along R q (phys R z) p j → ∀ r, Record R H x z j r → ¬Live F g r := by
  have l : Def V (up {nat} old) (fun v : Num V × Old V => Live F g v.2) := by
    apply (F.table g).member.comp (fun v : Num V × Old V => (F.first,v.2))
    rintro _ (rfl|⟨⟨j,_⟩,rfl⟩)
    · exact Term.snd _ _
    exact Term.const (j F.first)
  obtain ⟨i,⟨h,e⟩,min⟩ := leastNum H ((along_def R names q (phys R z) p).and
    (((record_def R names x z).and l).ex (olds H)))
    ⟨_,.inl rfl,x,⟨_,_,load,⟨rfl,rfl⟩,rfl,fun _ _ _ => Iff.rfl⟩,live⟩
  refine ⟨i,h,e,fun j lt u r w v => min j ?_ ⟨u,r,w,v⟩⟩
  rw [← congrFun (congrFun R.less _ ) _] at lt
  exact (num_lt names _ _).mp lt

theorem row_eq (a : Attached R s (base R z) (word R z) s) (e : R5WChanges.same R w z)
    (l : col R w < len R (word R w)) : get R s (phys R w) = head R w := by
  change get R s (R5WInternal.add R (base R w) (col R w)) = _
  rw [e.1] at l
  rw [e.2,head,e.1];exact a.2.2 _ l

variable (matchF : Matches R names ad B keys F) (ph : R5WFreeze.Physical R B) (run : F.run g)
  (src : R5WBranches.Source R A d) (pool : ∀ j, R5WBlocks.member H R d (u j))
include matchF ph run src pool

theorem logged (live : Live F g x) (load : Load R H x z f) (seen : Listed R (d j) (base R z) s)
    (a : Attached R s (base R z) (word R z) s) (lt : p < phys R z)
    (prior : Prior R s (phys R z) (phys R z) p) : ∃ b, Slot R H x p b := by
  have zh := (layer_of matchF ph run src pool live load).1
  have high : phys R z < len R s := by rw [a.1];exact R5WBlocks.shift_strict R _ zh
  let q := R5WHistory.once R s (phys R z)
  have corr := (((src.inspect j).layer seen).2 _ high (base_le R _ _)).1.2.1
  have simple := (src.simple j).simple seen high
  obtain ⟨i,path,⟨y,⟨w,h,ld,eq,rfl,cp⟩,ly⟩,min⟩ := closest names live load q p
  obtain ⟨r,low,resp,next⟩ : ∃ r < phys R w, R5WHistory.reply R q (phys R w) = R.S r ∧
      R5WHistory.Reaches R q r p := by
    rcases path with e|⟨b,l,t⟩
    · rw [e];exact prior
    exact ((corr _ b _ lt).mp t).resolve_left l.ne'
  have le := path.elim Eq.le (fun h => h.1.le)
  have reply : Reply R (head R w) r := by
    rw [← row_eq a eq (layer_of matchF ph run src pool ly ld).1]
    exact (simple.once le _).mp resp
  have mem := ((F.bottom_mem _ y).mp ly).1
  rw [matchF.table] at mem
  obtain ⟨b,_,_,child⟩ := mem
  obtain ⟨v,hq,u',w',step,c⟩ := (pool_iff matchF ph g b y).mp ⟨ly,signed matchF ph _ _ _ child⟩
  have hw : w = w' := by
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,ls,rfl⟩
    · exact (Load.unique R ld (zero_load R step)).1
    exact (Load.unique R ld (push_load R ls step)).1
  subst w'
  have pr := reply_unique R reply step.2.2.2.2
  subst r
  have rl := low.trans_le le
  rcases (R5WChanges.bound corr rl lt next).eq_or_lt with e|l
  · refine ⟨b,(cp p (e.trans_lt low) b).mp ?_⟩
    rcases c with ⟨rfl,_,rfl⟩|⟨_,_,s,rfl⟩
    · exact ⟨_,_,zero_load R step,one_entry.mpr ⟨e,rfl⟩⟩
    exact (inherit_slots R s step).mpr (.inr ⟨e,rfl⟩)
  rcases c with ⟨rfl,rfl,rfl⟩|⟨pos,_,sl,rfl⟩
  · obtain ⟨_,i,e⟩ := hq.1.resolve_right fun h => (lt_irrefl _ h.1)
    have m := pool i
    rw [e] at m
    have h := (inPool_iff H R d u').mpr m
    have root := R5WBranches.Source.atRoot R src h
    obtain ⟨j',e,_⟩ := h
    obtain ⟨z,t,u₁,_⟩ := ((corr _ rl _ lt).mp next).resolve_left l.ne'
    have r := (simple.once rl.le _).mp u₁
    rw [R5WHistory.OnceEdge,row_eq a (earlier_head step eq) root.closed.1] at r
    have bound := root.bound
    rw [e] at bound
    exact (none_of_closed R (src.marked j').2.1.1 bound root.closed _ r).elim
  have old := (origin R names ad).chosen F run pos hq
  apply False.elim
  refine min _ low (.inr ⟨rl,l,next⟩) v ⟨_,_,sl,earlier_head step eq,rfl,?_⟩ (present run old.1)
  intro k t b
  rw [← cp _ (t.trans low),inherit_slots R sl step,or_iff_left]
  exact fun h => t.ne h.1
end
end R5WRender
