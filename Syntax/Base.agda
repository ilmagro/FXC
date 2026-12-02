{-# OPTIONS --cubical-compatible --safe #-}

open import Agda.Primitive
open import Prelude.Logic
open import Prelude.Nat
open import Prelude.Vec

module Syntax.Base {𝑐 𝑑 𝑜 𝑠 𝑣} (Constructor : Set 𝑐)
                               (DeviceId : Set 𝑑)
                               (Operator : Set 𝑜)
                               (Sensor   : Set 𝑠)
                               (Var      : Set 𝑣) where

data Builtin : Set (𝑜 ⊔ 𝑠) where
  op         : Operator → Builtin -- not in Fig. 6
  sensor     : Sensor → Builtin
  exchange   : Builtin
  mux        : Builtin -- not in Fig. 6
  nfold      : Builtin
  self       : Builtin
  updateSelf : Builtin
  uid        : Builtin

mutual

  infix  9.6 `_
  infixl 9.5 _∙_
  infix  9.4 fun_⦅_⦆_
  infixr 9.3 val_≐_⨾_

  data Literal : Set (𝑐 ⊔ 𝑑 ⊔ 𝑜 ⊔ 𝑠 ⊔ 𝑣) where
    b       : Builtin → Literal
    fun_⦅_⦆_ : ∀ {n} → Var → Vec Var n → Expr → Literal
    c       : ∀ {n} → Constructor → Vec Literal n → Literal

  record NValue : Set (𝑐 ⊔ 𝑑 ⊔ 𝑜 ⊔ 𝑠 ⊔ 𝑣) where
    inductive
    constructor nvalue

    field
      l    : Literal -- local value
      {n}  : ℕ
      nbrs : Vec (DeviceId × Literal) n -- neighbour field value

  data Expr : Set (𝑐 ⊔ 𝑑 ⊔ 𝑜 ⊔ 𝑠 ⊔ 𝑣) where
    `_       : Var → Expr
    fun_⦅_⦆_  : ∀ {n} → Var → Vec Var n → Expr → Expr
    _∙_      : ∀ {n} → Expr → Vec Expr n → Expr
    val_≐_⨾_ : Var → Expr → Expr → Expr
    l        : Literal → Expr
    w        : NValue → Expr
