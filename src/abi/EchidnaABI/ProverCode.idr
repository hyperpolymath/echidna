-- SPDX-License-Identifier: MPL-2.0

||| The one-byte code of every prover backend on the FFI wire.
|||
||| `kind_to_u8` and `kind_from_u8` in src/rust/ffi/mod.rs are the shipped
||| encoder and decoder. This module states the same table and proves that no
||| two backends share a code. `tests/drift_test.rs` checks that this table and
||| the Rust one are the same, so the proof is about the shipped codes.
|||
||| `ProverKind` in EchidnaABI.Types names the thirty backends that have a
||| category and a logic here; `kindCodeAgrees` ties its codes to this table.
module EchidnaABI.ProverCode

import EchidnaABI.Types

%default total

||| Every backend the FFI can name.
public export
data Backend
  = Agda
  | Coq
  | Lean
  | Isabelle
  | Z3
  | CVC5
  | Metamath
  | HOLLight
  | Mizar
  | PVS
  | ACL2
  | HOL4
  | Idris2
  | Vampire
  | EProver
  | SPASS
  | AltErgo
  | FStar
  | Dafny
  | Why3
  | TLAPS
  | Twelf
  | Nuprl
  | Minlog
  | Imandra
  | GLPK
  | SCIP
  | MiniZinc
  | Chuffed
  | ORTools
  | TypedWasm
  | SPIN
  | CBMC
  | SeaHorn
  | CaDiCaL
  | Kissat
  | MiniSat
  | NuSMV
  | TLC
  | Alloy
  | Prism
  | UPPAAL
  | FramaC
  | Viper
  | Tamarin
  | ProVerif
  | KeY
  | DReal
  | ABC
  | TypeLL
  | KatagoriaVerifier
  | TropicalTypeChecker
  | ChoreographicTypeChecker
  | EpistemicTypeChecker
  | EchoTypeChecker
  | SessionTypeChecker
  | ModalTypeChecker
  | QTTTypeChecker
  | EffectRowTypeChecker
  | DependentTypeChecker
  | RefinementTypeChecker
  | OrdinaryTypeChecker
  | PhantomTypeChecker
  | PolymorphicTypeChecker
  | ExistentialTypeChecker
  | HigherKindedTypeChecker
  | RowTypeChecker
  | SubtypingTypeChecker
  | IntersectionTypeChecker
  | UnionTypeChecker
  | GradualTypeChecker
  | HoareTypeChecker
  | IndexedTypeChecker
  | LinearTypeChecker
  | AffineTypeChecker
  | RelevantTypeChecker
  | OrderedTypeChecker
  | UniquenessTypeChecker
  | ImmutableTypeChecker
  | CapabilityTypeChecker
  | BunchedTypeChecker
  | TemporalTypeChecker
  | ProvabilityTypeChecker
  | ImpureTypeChecker
  | CoeffectTypeChecker
  | ProbabilisticTypeChecker
  | DyadicTypeChecker
  | HomotopyTypeChecker
  | CubicalTypeChecker
  | Lean3
  | NominalTypeChecker
  | Abella
  | Dedukti
  | Cameleer
  | ACL2s
  | IsabelleZF
  | Boogie
  | Naproche
  | Matita
  | Arend
  | Athena
  | LambdaProlog
  | Mercury
  | Nitpick
  | Nunchaku
  | CubicalAgda
  | Zipperposition
  | Prover9
  | OpenSmt
  | SmtRat
  | Rocq
  | UppaalStratego
  | MizAR
  | GPUVerify
  | Faial
  | Leo3
  | Satallax
  | Lash
  | AgsyHOL
  | IProver
  | Princess
  | Twee
  | MetiTarski
  | CSI
  | AProVE
  | GNATprove
  | Stainless
  | LiquidHaskell
  | KeYmaeraX
  | Qepcad
  | Redlog
  | MleanCoP
  | IleanCoP
  | NanoCoP
  | MetTeL2
  | ELK
  | Konclude
  | Storm
  | ProB
  | EasyCrypt
  | CryptoVerif

||| The code of a backend.
public export
backendToU8 : Backend -> Bits8
backendToU8 Agda                     = 0
backendToU8 Coq                      = 1
backendToU8 Lean                     = 2
backendToU8 Isabelle                 = 3
backendToU8 Z3                       = 4
backendToU8 CVC5                     = 5
backendToU8 Metamath                 = 6
backendToU8 HOLLight                 = 7
backendToU8 Mizar                    = 8
backendToU8 PVS                      = 9
backendToU8 ACL2                     = 10
backendToU8 HOL4                     = 11
backendToU8 Idris2                   = 12
backendToU8 Vampire                  = 13
backendToU8 EProver                  = 14
backendToU8 SPASS                    = 15
backendToU8 AltErgo                  = 16
backendToU8 FStar                    = 17
backendToU8 Dafny                    = 18
backendToU8 Why3                     = 19
backendToU8 TLAPS                    = 20
backendToU8 Twelf                    = 21
backendToU8 Nuprl                    = 22
backendToU8 Minlog                   = 23
backendToU8 Imandra                  = 24
backendToU8 GLPK                     = 25
backendToU8 SCIP                     = 26
backendToU8 MiniZinc                 = 27
backendToU8 Chuffed                  = 28
backendToU8 ORTools                  = 29
backendToU8 TypedWasm                = 30
backendToU8 SPIN                     = 31
backendToU8 CBMC                     = 32
backendToU8 SeaHorn                  = 33
backendToU8 CaDiCaL                  = 34
backendToU8 Kissat                   = 35
backendToU8 MiniSat                  = 36
backendToU8 NuSMV                    = 37
backendToU8 TLC                      = 38
backendToU8 Alloy                    = 39
backendToU8 Prism                    = 40
backendToU8 UPPAAL                   = 41
backendToU8 FramaC                   = 42
backendToU8 Viper                    = 43
backendToU8 Tamarin                  = 44
backendToU8 ProVerif                 = 45
backendToU8 KeY                      = 46
backendToU8 DReal                    = 47
backendToU8 ABC                      = 48
backendToU8 TypeLL                   = 49
backendToU8 KatagoriaVerifier        = 50
backendToU8 TropicalTypeChecker      = 51
backendToU8 ChoreographicTypeChecker = 52
backendToU8 EpistemicTypeChecker     = 53
backendToU8 EchoTypeChecker          = 54
backendToU8 SessionTypeChecker       = 55
backendToU8 ModalTypeChecker         = 56
backendToU8 QTTTypeChecker           = 57
backendToU8 EffectRowTypeChecker     = 58
backendToU8 DependentTypeChecker     = 59
backendToU8 RefinementTypeChecker    = 60
backendToU8 OrdinaryTypeChecker      = 61
backendToU8 PhantomTypeChecker       = 62
backendToU8 PolymorphicTypeChecker   = 63
backendToU8 ExistentialTypeChecker   = 64
backendToU8 HigherKindedTypeChecker  = 65
backendToU8 RowTypeChecker           = 66
backendToU8 SubtypingTypeChecker     = 67
backendToU8 IntersectionTypeChecker  = 68
backendToU8 UnionTypeChecker         = 69
backendToU8 GradualTypeChecker       = 70
backendToU8 HoareTypeChecker         = 71
backendToU8 IndexedTypeChecker       = 72
backendToU8 LinearTypeChecker        = 73
backendToU8 AffineTypeChecker        = 74
backendToU8 RelevantTypeChecker      = 75
backendToU8 OrderedTypeChecker       = 76
backendToU8 UniquenessTypeChecker    = 77
backendToU8 ImmutableTypeChecker     = 78
backendToU8 CapabilityTypeChecker    = 79
backendToU8 BunchedTypeChecker       = 80
backendToU8 TemporalTypeChecker      = 81
backendToU8 ProvabilityTypeChecker   = 82
backendToU8 ImpureTypeChecker        = 83
backendToU8 CoeffectTypeChecker      = 84
backendToU8 ProbabilisticTypeChecker = 85
backendToU8 DyadicTypeChecker        = 86
backendToU8 HomotopyTypeChecker      = 87
backendToU8 CubicalTypeChecker       = 88
backendToU8 Lean3                    = 89
backendToU8 NominalTypeChecker       = 90
backendToU8 Abella                   = 91
backendToU8 Dedukti                  = 92
backendToU8 Cameleer                 = 93
backendToU8 ACL2s                    = 94
backendToU8 IsabelleZF               = 95
backendToU8 Boogie                   = 96
backendToU8 Naproche                 = 97
backendToU8 Matita                   = 98
backendToU8 Arend                    = 99
backendToU8 Athena                   = 100
backendToU8 LambdaProlog             = 101
backendToU8 Mercury                  = 102
backendToU8 Nitpick                  = 103
backendToU8 Nunchaku                 = 104
backendToU8 CubicalAgda              = 105
backendToU8 Zipperposition           = 106
backendToU8 Prover9                  = 107
backendToU8 OpenSmt                  = 108
backendToU8 SmtRat                   = 109
backendToU8 Rocq                     = 110
backendToU8 UppaalStratego           = 111
backendToU8 MizAR                    = 112
backendToU8 GPUVerify                = 113
backendToU8 Faial                    = 114
backendToU8 Leo3                     = 115
backendToU8 Satallax                 = 116
backendToU8 Lash                     = 117
backendToU8 AgsyHOL                  = 118
backendToU8 IProver                  = 119
backendToU8 Princess                 = 120
backendToU8 Twee                     = 121
backendToU8 MetiTarski               = 122
backendToU8 CSI                      = 123
backendToU8 AProVE                   = 124
backendToU8 GNATprove                = 125
backendToU8 Stainless                = 126
backendToU8 LiquidHaskell            = 127
backendToU8 KeYmaeraX                = 128
backendToU8 Qepcad                   = 129
backendToU8 Redlog                   = 130
backendToU8 MleanCoP                 = 131
backendToU8 IleanCoP                 = 132
backendToU8 NanoCoP                  = 133
backendToU8 MetTeL2                  = 134
backendToU8 ELK                      = 135
backendToU8 Konclude                 = 136
backendToU8 Storm                    = 137
backendToU8 ProB                     = 138
backendToU8 EasyCrypt                = 139
backendToU8 CryptoVerif              = 140

||| The backend of a code.
public export
backendFromU8 : Bits8 -> Maybe Backend
backendFromU8 0   = Just Agda
backendFromU8 1   = Just Coq
backendFromU8 2   = Just Lean
backendFromU8 3   = Just Isabelle
backendFromU8 4   = Just Z3
backendFromU8 5   = Just CVC5
backendFromU8 6   = Just Metamath
backendFromU8 7   = Just HOLLight
backendFromU8 8   = Just Mizar
backendFromU8 9   = Just PVS
backendFromU8 10  = Just ACL2
backendFromU8 11  = Just HOL4
backendFromU8 12  = Just Idris2
backendFromU8 13  = Just Vampire
backendFromU8 14  = Just EProver
backendFromU8 15  = Just SPASS
backendFromU8 16  = Just AltErgo
backendFromU8 17  = Just FStar
backendFromU8 18  = Just Dafny
backendFromU8 19  = Just Why3
backendFromU8 20  = Just TLAPS
backendFromU8 21  = Just Twelf
backendFromU8 22  = Just Nuprl
backendFromU8 23  = Just Minlog
backendFromU8 24  = Just Imandra
backendFromU8 25  = Just GLPK
backendFromU8 26  = Just SCIP
backendFromU8 27  = Just MiniZinc
backendFromU8 28  = Just Chuffed
backendFromU8 29  = Just ORTools
backendFromU8 30  = Just TypedWasm
backendFromU8 31  = Just SPIN
backendFromU8 32  = Just CBMC
backendFromU8 33  = Just SeaHorn
backendFromU8 34  = Just CaDiCaL
backendFromU8 35  = Just Kissat
backendFromU8 36  = Just MiniSat
backendFromU8 37  = Just NuSMV
backendFromU8 38  = Just TLC
backendFromU8 39  = Just Alloy
backendFromU8 40  = Just Prism
backendFromU8 41  = Just UPPAAL
backendFromU8 42  = Just FramaC
backendFromU8 43  = Just Viper
backendFromU8 44  = Just Tamarin
backendFromU8 45  = Just ProVerif
backendFromU8 46  = Just KeY
backendFromU8 47  = Just DReal
backendFromU8 48  = Just ABC
backendFromU8 49  = Just TypeLL
backendFromU8 50  = Just KatagoriaVerifier
backendFromU8 51  = Just TropicalTypeChecker
backendFromU8 52  = Just ChoreographicTypeChecker
backendFromU8 53  = Just EpistemicTypeChecker
backendFromU8 54  = Just EchoTypeChecker
backendFromU8 55  = Just SessionTypeChecker
backendFromU8 56  = Just ModalTypeChecker
backendFromU8 57  = Just QTTTypeChecker
backendFromU8 58  = Just EffectRowTypeChecker
backendFromU8 59  = Just DependentTypeChecker
backendFromU8 60  = Just RefinementTypeChecker
backendFromU8 61  = Just OrdinaryTypeChecker
backendFromU8 62  = Just PhantomTypeChecker
backendFromU8 63  = Just PolymorphicTypeChecker
backendFromU8 64  = Just ExistentialTypeChecker
backendFromU8 65  = Just HigherKindedTypeChecker
backendFromU8 66  = Just RowTypeChecker
backendFromU8 67  = Just SubtypingTypeChecker
backendFromU8 68  = Just IntersectionTypeChecker
backendFromU8 69  = Just UnionTypeChecker
backendFromU8 70  = Just GradualTypeChecker
backendFromU8 71  = Just HoareTypeChecker
backendFromU8 72  = Just IndexedTypeChecker
backendFromU8 73  = Just LinearTypeChecker
backendFromU8 74  = Just AffineTypeChecker
backendFromU8 75  = Just RelevantTypeChecker
backendFromU8 76  = Just OrderedTypeChecker
backendFromU8 77  = Just UniquenessTypeChecker
backendFromU8 78  = Just ImmutableTypeChecker
backendFromU8 79  = Just CapabilityTypeChecker
backendFromU8 80  = Just BunchedTypeChecker
backendFromU8 81  = Just TemporalTypeChecker
backendFromU8 82  = Just ProvabilityTypeChecker
backendFromU8 83  = Just ImpureTypeChecker
backendFromU8 84  = Just CoeffectTypeChecker
backendFromU8 85  = Just ProbabilisticTypeChecker
backendFromU8 86  = Just DyadicTypeChecker
backendFromU8 87  = Just HomotopyTypeChecker
backendFromU8 88  = Just CubicalTypeChecker
backendFromU8 89  = Just Lean3
backendFromU8 90  = Just NominalTypeChecker
backendFromU8 91  = Just Abella
backendFromU8 92  = Just Dedukti
backendFromU8 93  = Just Cameleer
backendFromU8 94  = Just ACL2s
backendFromU8 95  = Just IsabelleZF
backendFromU8 96  = Just Boogie
backendFromU8 97  = Just Naproche
backendFromU8 98  = Just Matita
backendFromU8 99  = Just Arend
backendFromU8 100 = Just Athena
backendFromU8 101 = Just LambdaProlog
backendFromU8 102 = Just Mercury
backendFromU8 103 = Just Nitpick
backendFromU8 104 = Just Nunchaku
backendFromU8 105 = Just CubicalAgda
backendFromU8 106 = Just Zipperposition
backendFromU8 107 = Just Prover9
backendFromU8 108 = Just OpenSmt
backendFromU8 109 = Just SmtRat
backendFromU8 110 = Just Rocq
backendFromU8 111 = Just UppaalStratego
backendFromU8 112 = Just MizAR
backendFromU8 113 = Just GPUVerify
backendFromU8 114 = Just Faial
backendFromU8 115 = Just Leo3
backendFromU8 116 = Just Satallax
backendFromU8 117 = Just Lash
backendFromU8 118 = Just AgsyHOL
backendFromU8 119 = Just IProver
backendFromU8 120 = Just Princess
backendFromU8 121 = Just Twee
backendFromU8 122 = Just MetiTarski
backendFromU8 123 = Just CSI
backendFromU8 124 = Just AProVE
backendFromU8 125 = Just GNATprove
backendFromU8 126 = Just Stainless
backendFromU8 127 = Just LiquidHaskell
backendFromU8 128 = Just KeYmaeraX
backendFromU8 129 = Just Qepcad
backendFromU8 130 = Just Redlog
backendFromU8 131 = Just MleanCoP
backendFromU8 132 = Just IleanCoP
backendFromU8 133 = Just NanoCoP
backendFromU8 134 = Just MetTeL2
backendFromU8 135 = Just ELK
backendFromU8 136 = Just Konclude
backendFromU8 137 = Just Storm
backendFromU8 138 = Just ProB
backendFromU8 139 = Just EasyCrypt
backendFromU8 140 = Just CryptoVerif
backendFromU8 _   = Nothing

||| Decoding the code of a backend gives that backend.
public export
backendRoundtrip : (b : Backend) -> backendFromU8 (backendToU8 b) = Just b
backendRoundtrip Agda                     = Refl
backendRoundtrip Coq                      = Refl
backendRoundtrip Lean                     = Refl
backendRoundtrip Isabelle                 = Refl
backendRoundtrip Z3                       = Refl
backendRoundtrip CVC5                     = Refl
backendRoundtrip Metamath                 = Refl
backendRoundtrip HOLLight                 = Refl
backendRoundtrip Mizar                    = Refl
backendRoundtrip PVS                      = Refl
backendRoundtrip ACL2                     = Refl
backendRoundtrip HOL4                     = Refl
backendRoundtrip Idris2                   = Refl
backendRoundtrip Vampire                  = Refl
backendRoundtrip EProver                  = Refl
backendRoundtrip SPASS                    = Refl
backendRoundtrip AltErgo                  = Refl
backendRoundtrip FStar                    = Refl
backendRoundtrip Dafny                    = Refl
backendRoundtrip Why3                     = Refl
backendRoundtrip TLAPS                    = Refl
backendRoundtrip Twelf                    = Refl
backendRoundtrip Nuprl                    = Refl
backendRoundtrip Minlog                   = Refl
backendRoundtrip Imandra                  = Refl
backendRoundtrip GLPK                     = Refl
backendRoundtrip SCIP                     = Refl
backendRoundtrip MiniZinc                 = Refl
backendRoundtrip Chuffed                  = Refl
backendRoundtrip ORTools                  = Refl
backendRoundtrip TypedWasm                = Refl
backendRoundtrip SPIN                     = Refl
backendRoundtrip CBMC                     = Refl
backendRoundtrip SeaHorn                  = Refl
backendRoundtrip CaDiCaL                  = Refl
backendRoundtrip Kissat                   = Refl
backendRoundtrip MiniSat                  = Refl
backendRoundtrip NuSMV                    = Refl
backendRoundtrip TLC                      = Refl
backendRoundtrip Alloy                    = Refl
backendRoundtrip Prism                    = Refl
backendRoundtrip UPPAAL                   = Refl
backendRoundtrip FramaC                   = Refl
backendRoundtrip Viper                    = Refl
backendRoundtrip Tamarin                  = Refl
backendRoundtrip ProVerif                 = Refl
backendRoundtrip KeY                      = Refl
backendRoundtrip DReal                    = Refl
backendRoundtrip ABC                      = Refl
backendRoundtrip TypeLL                   = Refl
backendRoundtrip KatagoriaVerifier        = Refl
backendRoundtrip TropicalTypeChecker      = Refl
backendRoundtrip ChoreographicTypeChecker = Refl
backendRoundtrip EpistemicTypeChecker     = Refl
backendRoundtrip EchoTypeChecker          = Refl
backendRoundtrip SessionTypeChecker       = Refl
backendRoundtrip ModalTypeChecker         = Refl
backendRoundtrip QTTTypeChecker           = Refl
backendRoundtrip EffectRowTypeChecker     = Refl
backendRoundtrip DependentTypeChecker     = Refl
backendRoundtrip RefinementTypeChecker    = Refl
backendRoundtrip OrdinaryTypeChecker      = Refl
backendRoundtrip PhantomTypeChecker       = Refl
backendRoundtrip PolymorphicTypeChecker   = Refl
backendRoundtrip ExistentialTypeChecker   = Refl
backendRoundtrip HigherKindedTypeChecker  = Refl
backendRoundtrip RowTypeChecker           = Refl
backendRoundtrip SubtypingTypeChecker     = Refl
backendRoundtrip IntersectionTypeChecker  = Refl
backendRoundtrip UnionTypeChecker         = Refl
backendRoundtrip GradualTypeChecker       = Refl
backendRoundtrip HoareTypeChecker         = Refl
backendRoundtrip IndexedTypeChecker       = Refl
backendRoundtrip LinearTypeChecker        = Refl
backendRoundtrip AffineTypeChecker        = Refl
backendRoundtrip RelevantTypeChecker      = Refl
backendRoundtrip OrderedTypeChecker       = Refl
backendRoundtrip UniquenessTypeChecker    = Refl
backendRoundtrip ImmutableTypeChecker     = Refl
backendRoundtrip CapabilityTypeChecker    = Refl
backendRoundtrip BunchedTypeChecker       = Refl
backendRoundtrip TemporalTypeChecker      = Refl
backendRoundtrip ProvabilityTypeChecker   = Refl
backendRoundtrip ImpureTypeChecker        = Refl
backendRoundtrip CoeffectTypeChecker      = Refl
backendRoundtrip ProbabilisticTypeChecker = Refl
backendRoundtrip DyadicTypeChecker        = Refl
backendRoundtrip HomotopyTypeChecker      = Refl
backendRoundtrip CubicalTypeChecker       = Refl
backendRoundtrip Lean3                    = Refl
backendRoundtrip NominalTypeChecker       = Refl
backendRoundtrip Abella                   = Refl
backendRoundtrip Dedukti                  = Refl
backendRoundtrip Cameleer                 = Refl
backendRoundtrip ACL2s                    = Refl
backendRoundtrip IsabelleZF               = Refl
backendRoundtrip Boogie                   = Refl
backendRoundtrip Naproche                 = Refl
backendRoundtrip Matita                   = Refl
backendRoundtrip Arend                    = Refl
backendRoundtrip Athena                   = Refl
backendRoundtrip LambdaProlog             = Refl
backendRoundtrip Mercury                  = Refl
backendRoundtrip Nitpick                  = Refl
backendRoundtrip Nunchaku                 = Refl
backendRoundtrip CubicalAgda              = Refl
backendRoundtrip Zipperposition           = Refl
backendRoundtrip Prover9                  = Refl
backendRoundtrip OpenSmt                  = Refl
backendRoundtrip SmtRat                   = Refl
backendRoundtrip Rocq                     = Refl
backendRoundtrip UppaalStratego           = Refl
backendRoundtrip MizAR                    = Refl
backendRoundtrip GPUVerify                = Refl
backendRoundtrip Faial                    = Refl
backendRoundtrip Leo3                     = Refl
backendRoundtrip Satallax                 = Refl
backendRoundtrip Lash                     = Refl
backendRoundtrip AgsyHOL                  = Refl
backendRoundtrip IProver                  = Refl
backendRoundtrip Princess                 = Refl
backendRoundtrip Twee                     = Refl
backendRoundtrip MetiTarski               = Refl
backendRoundtrip CSI                      = Refl
backendRoundtrip AProVE                   = Refl
backendRoundtrip GNATprove                = Refl
backendRoundtrip Stainless                = Refl
backendRoundtrip LiquidHaskell            = Refl
backendRoundtrip KeYmaeraX                = Refl
backendRoundtrip Qepcad                   = Refl
backendRoundtrip Redlog                   = Refl
backendRoundtrip MleanCoP                 = Refl
backendRoundtrip IleanCoP                 = Refl
backendRoundtrip NanoCoP                  = Refl
backendRoundtrip MetTeL2                  = Refl
backendRoundtrip ELK                      = Refl
backendRoundtrip Konclude                 = Refl
backendRoundtrip Storm                    = Refl
backendRoundtrip ProB                     = Refl
backendRoundtrip EasyCrypt                = Refl
backendRoundtrip CryptoVerif              = Refl

||| No two backends share a code.
public export
backendToU8Injective : (a, b : Backend) -> backendToU8 a = backendToU8 b -> a = b
backendToU8Injective a b same =
  justInjective $
    trans (sym (backendRoundtrip a)) $
      trans (cong backendFromU8 same) (backendRoundtrip b)
  where
    justInjective : {0 x, y : Backend} -> Just x = Just y -> x = y
    justInjective Refl = Refl

||| The backend a `ProverKind` names.
public export
kindBackend : ProverKind -> Backend
kindBackend Agda     = Agda
kindBackend Coq      = Coq
kindBackend Lean     = Lean
kindBackend Isabelle = Isabelle
kindBackend Z3       = Z3
kindBackend CVC5     = CVC5
kindBackend Metamath = Metamath
kindBackend HOLLight = HOLLight
kindBackend Mizar    = Mizar
kindBackend PVS      = PVS
kindBackend ACL2     = ACL2
kindBackend HOL4     = HOL4
kindBackend Idris2   = Idris2
kindBackend Vampire  = Vampire
kindBackend EProver  = EProver
kindBackend SPASS    = SPASS
kindBackend AltErgo  = AltErgo
kindBackend FStar    = FStar
kindBackend Dafny    = Dafny
kindBackend Why3     = Why3
kindBackend TLAPS    = TLAPS
kindBackend Twelf    = Twelf
kindBackend Nuprl    = Nuprl
kindBackend Minlog   = Minlog
kindBackend Imandra  = Imandra
kindBackend GLPK     = GLPK
kindBackend SCIP     = SCIP
kindBackend MiniZinc = MiniZinc
kindBackend Chuffed  = Chuffed
kindBackend ORTools  = ORTools

||| A `ProverKind` has the code of the backend it names.
public export
kindCodeAgrees : (k : ProverKind) -> backendToU8 (kindBackend k) = proverKindToU8 k
kindCodeAgrees Agda     = Refl
kindCodeAgrees Coq      = Refl
kindCodeAgrees Lean     = Refl
kindCodeAgrees Isabelle = Refl
kindCodeAgrees Z3       = Refl
kindCodeAgrees CVC5     = Refl
kindCodeAgrees Metamath = Refl
kindCodeAgrees HOLLight = Refl
kindCodeAgrees Mizar    = Refl
kindCodeAgrees PVS      = Refl
kindCodeAgrees ACL2     = Refl
kindCodeAgrees HOL4     = Refl
kindCodeAgrees Idris2   = Refl
kindCodeAgrees Vampire  = Refl
kindCodeAgrees EProver  = Refl
kindCodeAgrees SPASS    = Refl
kindCodeAgrees AltErgo  = Refl
kindCodeAgrees FStar    = Refl
kindCodeAgrees Dafny    = Refl
kindCodeAgrees Why3     = Refl
kindCodeAgrees TLAPS    = Refl
kindCodeAgrees Twelf    = Refl
kindCodeAgrees Nuprl    = Refl
kindCodeAgrees Minlog   = Refl
kindCodeAgrees Imandra  = Refl
kindCodeAgrees GLPK     = Refl
kindCodeAgrees SCIP     = Refl
kindCodeAgrees MiniZinc = Refl
kindCodeAgrees Chuffed  = Refl
kindCodeAgrees ORTools  = Refl
