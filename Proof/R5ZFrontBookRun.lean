import R5ZFrontBookLog

/-! 同时处理成功的头、单树、包和整个森林。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5ZFrontBook
open R5ZTipOrder (Book All Valid)
open R5ZTipStruct (Tip Tree Packet Stage batch stage collect read_even read_odd read_cross read_change
  tipStep crossStep changeStep seq forest)
open R5ZTipRoom (pass)
open R5ZFrontTipRoom (code)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ} {f : X → Option Z} {m n : ℕ}

noncomputable abbrev raw (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (f : X → Option Z) (m n : ℕ) := stage (code A a) (code B b) (pass A B f) m n

theorem even {j x w log v} {t : Log X Z}
    (ih : At A B a b f m n (raw A B a b f m n) t)
    (r : ReadTip A (Local A m) (.even j x w))
    (e : (raw A B a b f m (n+1)).convertTip (.even j x w) = some (log,v))
    (g : All (fun r : X × Z => B.side.valid r.2) log) :
    Result A B a b ((note A B a b f m n t).tip (.even j x w)) ((Valid B.side).tip v)
      (fun I K => (View A B f m I K).tip (.even j x w) ∧
        (Ref A B f m (n+1) I K).convertTip (.even j x w) = some (log,v)) := by
  obtain ⟨u,as,l,bs,z,y,d,read,go,run,write,q⟩ := read_even (a:=code A a) (b:=code B b)
    (f:=pass A B f) (m:=m) (s:=raw A B a b f m n) e
  cases q
  cases r with
  | even h atoms =>
    have sub := R5ZTipDepth.nested A.C A.side.F a A.fuel read
    obtain ⟨i,k⟩ := List.forall_mem_append.mp g
    obtain ⟨good,dst,recall⟩ := many ih.tip (fun _ j => atoms _ (sub j)) go i
    obtain ⟨body,len,covered,_⟩ := unpacked (A:=B) write
    have val : (Valid B.side).tip (.even j y d) :=
      evenValid j ⟨z,k _ (.head _),body,len⟩ (fun _ e => dst _ (covered e))
    change f u = some z at run
    change batch (stage (code A a) (code B b) (pass A B f) m n).convertTip as = _ at go
    have eq : (note A B a b f m n t).tip (.even j x w) =
        as.flatMap t.tip ++ [row B w bs z d] := by simp [note,read,go,run,write]
    rw [eq]
    have here : Usable A B a (row B w bs z d) :=
      ⟨⟨fun _ j => valid (atoms _ j),dst⟩,ordered read go⟩
    refine ⟨List.forall_mem_append.mpr ⟨good,List.forall_mem_singleton.mpr here⟩,val,?_⟩
    intro I K h'
    obtain ⟨p,g'⟩ := split h'
    obtain ⟨⟨⟨c,s⟩,⟨b',l'⟩⟩,o,sep⟩ := g' _ (.head _)
    obtain ⟨dem,size⟩ := max_le_iff.mp l'
    have src : I.book.Admits m x w := ⟨⟨s,c,h.1.low,h.1.small,h.2,h.1.live⟩,h.1.frame⟩
    obtain ⟨rd,cov⟩ := compress (A:=I.book) read o src
    have wr := expand (A:=K.book) write sep b' size
    obtain ⟨kids,go'⟩ := recall I K p
    refine ⟨ReadTip.even ⟨src,n,l,y,d,z,bs,u,as,rd,go',run,wr,b',dem,size⟩
      (fun t i => kids _ ((cov t).mpr i)),?_⟩
    change tipStep I.book.code K.book.code (pass A B f) m (Ref A B f m n I K) (.even j x w) = _
    simp [tipStep,seq,rd,go',show (pass A B f).head = f from rfl,run,wr]

theorem record (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ) (f : X → Option Z)
    (m n : ℕ) : At A B a b f m n (raw A B a b f m n) (notes A B a b f m n) := by
  induction n with
  | zero => constructor <;> intro _ _ _ _ e <;> contradiction
  | succ n ih =>
    let s := raw A B a b f m n
    let t := notes A B a b f m n
    rw [notes]
    constructor
    · rintro (_|⟨j,c,h⟩|⟨j,x,w⟩) log v r e g
      · change some ([],Tip.dual) = some (log,v) at e
        cases e
        exact ⟨(fun _ i => nomatch i),⟨1,trivial⟩,fun _ _ _ => ⟨.dual,rfl⟩⟩
      · obtain ⟨_,_,_,_,d,f',q⟩ := read_odd (a:=code A a) (b:=code B b) (f:=pass A B f) (m:=m) (s:=s) e
        cases q
        cases r with
        | odd fees high =>
          obtain ⟨p,k⟩ := List.forall_mem_append.mp g
          obtain ⟨i,u,l⟩ := many ih.fees fees d p
          obtain ⟨o,v,r⟩ := many ih.tree high f' k
          refine ⟨List.forall_mem_append.mpr ⟨i,o⟩,oddValid j u v,?_⟩
          intro I K b'
          change Ready I K a b (c.flatMap (fun q => t.packet q.2) ++ h.flatMap t.tree) at b'
          obtain ⟨g',d'⟩ := l I K (split b').1
          obtain ⟨m',k'⟩ := r I K (split b').2
          refine ⟨.odd g' m',?_⟩
          change tipStep I.book.code K.book.code (pass A B f) m (Ref A B f m n I K) (.odd j c h) = _
          simp [tipStep,seq,d',k']
      exact even ih r e g
    · rintro ⟨u,p⟩ log v ⟨i,j⟩ e g
      obtain ⟨_,_,_,_,d,h,q⟩ := read_cross (s:=s) e
      cases q
      obtain ⟨x,y⟩ := List.forall_mem_append.mp g
      obtain ⟨g₁,v₁,r₁⟩ := ih.tip i d x
      obtain ⟨g₂,v₂,r₂⟩ := ih.packet j h y
      refine ⟨List.forall_mem_append.mpr ⟨g₁,g₂⟩,treeValid v₁ v₂,?_⟩
      intro I K b'
      change Ready I K a b (t.tip u ++ t.packet p) at b'
      obtain ⟨a₁,d₁⟩ := r₁ I K (split b').1
      obtain ⟨a₂,d₂⟩ := r₂ I K (split b').2
      refine ⟨.mk a₁ a₂,?_⟩
      change crossStep (Ref A B f m n I K) (.mk u p) = _
      simp [crossStep,seq,d₁,d₂]
    rintro ⟨l,x⟩ log v ⟨i,j⟩ e g
    obtain ⟨_,_,_,d,h,q⟩ := read_change (f:=pass A B f) (s:=s) e
    cases q
    obtain ⟨k,p,r⟩ := many ih.tree i d g
    refine ⟨k,packetValid p _,?_⟩
    intro I K b'
    obtain ⟨z,d'⟩ := r I K b'
    refine ⟨.mk z j,?_⟩
    change changeStep (pass A B f) (Ref A B f m n I K) (.mk l x) = _
    simp [changeStep,seq,d',h]
end R5ZFrontBook
