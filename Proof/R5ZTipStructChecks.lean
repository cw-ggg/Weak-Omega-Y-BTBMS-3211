import R5ZTipStructBridge

namespace R5ZTipStruct.Checks

/-- 旧名有空档而且可能重复。 -/
theorem gaps : fresh [] = 0 ∧ fresh [4,0,4] = 5 := ⟨rfl,rfl⟩

/-- 低链共两棵树。第一枚收费头的高孩子含额外的旧名 3。
    沿低链收集不进入高段，计算全支撑必须进入。 -/
theorem low_path :
    let d : Tip ℕ := .dual
    let a : Tip ℕ := .odd 0 [] [.mk d (.mk [] 3)]
    let w : Packet ℕ := .mk [.mk a (.mk [.mk d (.mk [] 0)] 1)] 4
    collectAt 3 [w] = [a,d] ∧ tailsAt (fun i => [i]) 3 [w] = [0,1,4] ∧
    (scan (fun i => [i]) 7).packet w = [3,0,1,4] := ⟨rfl,rfl,rfl⟩

/-- 一个偶头压出两枚不同的内头。验证先按字典调用，再调用外层压头，
    `m = 5` 原样传递；预算少一层则遇到失败。此处只检验控制流。 -/
theorem order :
    let k : Grade := ⟨0,by decide⟩
    let a : Codec ℕ := ⟨fun i => [i],fun _ => [4,0],
      fun m _ x _ => some (x+m,if x = 7 then [.even k 1 [],.even k 2 []] else []),
      fun _ _ z _ => some (z,[])⟩
    let f : Pass ℕ ℕ := ⟨some,fun x => some (x+1)⟩
    let t : Tip ℕ := .even k 7 []
    (stage a a f 5 1).convertTip t = none ∧
    (stage a a f 5 2).convertTip t = some ([(6,7),(7,8),(12,13)],.even k 13 []) := ⟨rfl,rfl⟩

/-- 双宿主作为孩子，外层收费头保留实付父号和高段顺序。 -/
theorem payments (a b : Codec ℕ) :
    let f : Pass ℕ ℕ := ⟨fun x => some (x+1),fun _ => none⟩
    let child : ℕ → Tree ℕ := fun i => .mk .dual (.mk [] i)
    let t : Tip ℕ := .odd 1 [(2,.mk [child 4] 3),(0,.mk [] 1)] [child 0]
    (stage a b f 5 4).convertTip t =
      some ([],.odd 1 [(2,.mk [child 5] 4),(0,.mk [] 2)] [child 1]) := rfl

end R5ZTipStruct.Checks
