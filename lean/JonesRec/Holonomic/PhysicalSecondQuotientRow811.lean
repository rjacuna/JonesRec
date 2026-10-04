import JonesRec.Holonomic.PhysicalSecondLocalInputBinding811

-- Source SHA256 2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff
namespace JonesRec.Holonomic.PhysicalSecondQuotientRow811
noncomputable section
variable {K : Type*} [Field K]
def numerator0 (v N Z : K) : K := ((1 : K)*Z^1)+((-1 : K)*v^2*N^2)+((-1 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^4)
def denominator0 (v N Z : K) : K := ((1 : K)*v^10*N^8)+((-1 : K)*v^14*N^10)+((-1 : K)*v^14*N^10*Z^1)+((1 : K)*v^18*N^12*Z^1)
def value0 (v N Z : K) : K := numerator0 v N Z / denominator0 v N Z
def numerator1 (v N Z : K) : K := ((1 : K)*Z^1)+((-1 : K)*v^2*N^2)+((-1 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^4)+((-1 : K)*v^6*N^4*Z^1)+((1 : K)*v^8*N^6)+((1 : K)*v^8*N^6*Z^1)+((-1 : K)*v^10*N^8)
def denominator1 (v N Z : K) : K := ((1 : K)*v^14*N^10)+((-1 : K)*v^18*N^12)+((-1 : K)*v^18*N^12*Z^1)+((1 : K)*v^22*N^14*Z^1)
def value1 (v N Z : K) : K := numerator1 v N Z / denominator1 v N Z
def numerator2 (v N Z : K) : K := ((1 : K)*Z^1)+((-1 : K)*v^2*N^2)+((-1 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^4)+((-2 : K)*v^6*N^4*Z^1)+((2 : K)*v^8*N^6)+((2 : K)*v^8*N^6*Z^1)+((-2 : K)*v^10*N^8)+((1 : K)*v^12*N^8*Z^1)+((-1 : K)*v^14*N^10)+((-1 : K)*v^14*N^10*Z^1)+((1 : K)*v^16*N^12)
def denominator2 (v N Z : K) : K := ((1 : K)*v^18*N^12)+((-1 : K)*v^22*N^14)+((-1 : K)*v^22*N^14*Z^1)+((1 : K)*v^26*N^16*Z^1)
def value2 (v N Z : K) : K := numerator2 v N Z / denominator2 v N Z
def numerator3 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*Z^1)+((1 : K)*v^2*N^2)+((1 : K)*v^2*N^2*Z^1)+((-1 : K)*v^4*N^2)+((-1 : K)*v^4*N^2*Z^1)+((-1 : K)*v^4*N^4)+((1 : K)*v^6*N^4)
def denominator3 (v N Z : K) : K := ((1 : K)*v^9*N^6)+((-1 : K)*v^13*N^8)+((-1 : K)*v^13*N^8*Z^1)+((1 : K)*v^17*N^10*Z^1)
def value3 (v N Z : K) : K := numerator3 v N Z / denominator3 v N Z
def numerator4 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*N^2)+((2 : K)*v^2*N^2*Z^1)+((-2 : K)*v^4*N^4)+((-1 : K)*v^4*N^4*Z^1)+((-2 : K)*v^6*N^4*Z^1)+((1 : K)*v^6*N^6)+((1 : K)*v^8*N^4*Z^1)+((2 : K)*v^8*N^6)+((3 : K)*v^8*N^6*Z^1)+((-1 : K)*v^10*N^6)+((-1 : K)*v^10*N^6*Z^1)+((-3 : K)*v^10*N^8)+((-1 : K)*v^10*N^8*Z^1)+((1 : K)*v^12*N^8)+((1 : K)*v^12*N^10)
def denominator4 (v N Z : K) : K := ((1 : K)*v^16*N^10)+((-1 : K)*v^20*N^12)+((-1 : K)*v^20*N^12*Z^1)+((1 : K)*v^24*N^14*Z^1)
def value4 (v N Z : K) : K := numerator4 v N Z / denominator4 v N Z
def numerator5 (v N Z : K) : K := ((1 : K)*Z^1)+((-1 : K)*v^2*N^2)+((-2 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^2*Z^1)+((2 : K)*v^4*N^4)+((1 : K)*v^4*N^4*Z^1)+((-1 : K)*v^6*N^4)+((-1 : K)*v^6*N^4*Z^1)+((-1 : K)*v^6*N^6)+((1 : K)*v^8*N^6)+((-1 : K)*v^10*N^6*Z^1)+((1 : K)*v^12*N^8)+((1 : K)*v^12*N^8*Z^1)+((-1 : K)*v^14*N^10)
def denominator5 (v N Z : K) : K := ((-1 : K)*v^20*N^12)+((1 : K)*v^24*N^14*Z^1)
def value5 (v N Z : K) : K := numerator5 v N Z / denominator5 v N Z
def numerator6 (v N Z : K) : K := ((32 : K)*Z^1)+((-48 : K)*Z^2)+((-32 : K)*v^2*N^2)+((16 : K)*v^2*N^2*Z^1)+((48 : K)*v^2*N^2*Z^2)+((-16 : K)*v^4*N^2*Z^1)+((32 : K)*v^4*N^2*Z^2)+((32 : K)*v^4*N^4)+((-48 : K)*v^4*N^4*Z^1)+((16 : K)*v^6*N^4)+((-16 : K)*v^6*N^4*Z^1)+((-32 : K)*v^6*N^4*Z^2)+((-16 : K)*v^8*N^6)+((32 : K)*v^8*N^6*Z^1)
def denominator6 (v N Z : K) : K := ((-16 : K)*v^12*N^8)+((32 : K)*v^12*N^8*Z^1)+((16 : K)*v^16*N^10)+((-16 : K)*v^16*N^10*Z^1)+((-32 : K)*v^16*N^10*Z^2)+((-16 : K)*v^20*N^12*Z^1)+((32 : K)*v^20*N^12*Z^2)
def value6 (v N Z : K) : K := numerator6 v N Z / denominator6 v N Z
def numerator7 (v N Z : K) : K := ((32 : K)*Z^1)+((-48 : K)*Z^2)+((-32 : K)*v^2*N^2)+((16 : K)*v^2*N^2*Z^1)+((48 : K)*v^2*N^2*Z^2)+((-16 : K)*v^4*N^2*Z^1)+((32 : K)*v^4*N^2*Z^2)+((32 : K)*v^4*N^4)+((-48 : K)*v^4*N^4*Z^1)+((16 : K)*v^6*N^4)+((-48 : K)*v^6*N^4*Z^1)+((16 : K)*v^6*N^4*Z^2)+((16 : K)*v^8*N^6)+((16 : K)*v^8*N^6*Z^1)+((-48 : K)*v^8*N^6*Z^2)+((16 : K)*v^10*N^6*Z^1)+((-32 : K)*v^10*N^6*Z^2)+((-32 : K)*v^10*N^8)+((48 : K)*v^10*N^8*Z^1)+((-16 : K)*v^12*N^8)+((16 : K)*v^12*N^8*Z^1)+((32 : K)*v^12*N^8*Z^2)+((16 : K)*v^14*N^10)+((-32 : K)*v^14*N^10*Z^1)
def denominator7 (v N Z : K) : K := ((-16 : K)*v^16*N^10)+((32 : K)*v^16*N^10*Z^1)+((16 : K)*v^20*N^12)+((-16 : K)*v^20*N^12*Z^1)+((-32 : K)*v^20*N^12*Z^2)+((-16 : K)*v^24*N^14*Z^1)+((32 : K)*v^24*N^14*Z^2)
def value7 (v N Z : K) : K := numerator7 v N Z / denominator7 v N Z
def numerator8 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*N^2)+((2 : K)*v^2*N^2*Z^1)+((-2 : K)*v^4*N^4)+((-1 : K)*v^4*N^4*Z^1)+((-1 : K)*v^6*N^4*Z^1)+((1 : K)*v^6*N^6)+((-1 : K)*v^6*N^6*Z^1)+((1 : K)*v^8*N^4*Z^1)+((1 : K)*v^8*N^6)+((3 : K)*v^8*N^6*Z^1)+((1 : K)*v^8*N^8)+((1 : K)*v^8*N^8*Z^1)+((-1 : K)*v^10*N^6)+((-1 : K)*v^10*N^6*Z^1)+((-3 : K)*v^10*N^8)+((-2 : K)*v^10*N^8*Z^1)+((-1 : K)*v^10*N^10)+((1 : K)*v^12*N^8)+((2 : K)*v^12*N^10)+((-1 : K)*v^14*N^8*Z^1)+((1 : K)*v^16*N^10)+((1 : K)*v^16*N^10*Z^1)+((-1 : K)*v^18*N^12)
def denominator8 (v N Z : K) : K := ((1 : K)*v^16*N^10)+((-1 : K)*v^20*N^12)+((-1 : K)*v^20*N^12*Z^1)+((-1 : K)*v^22*N^14)+((1 : K)*v^24*N^14*Z^1)+((1 : K)*v^26*N^16)+((1 : K)*v^26*N^16*Z^1)+((-1 : K)*v^30*N^18*Z^1)
def value8 (v N Z : K) : K := numerator8 v N Z / denominator8 v N Z
def numerator9 (v N Z : K) : K := ((1 : K)*Z^1)+((-2 : K)*v^2*Z^1)+((-1 : K)*v^2*N^2)+((-1 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*Z^1)+((2 : K)*v^4*N^2)+((2 : K)*v^4*N^2*Z^1)+((1 : K)*v^4*N^4)+((-1 : K)*v^6*N^2)+((-1 : K)*v^6*N^2*Z^1)+((-2 : K)*v^6*N^4)+((1 : K)*v^8*N^4)
def denominator9 (v N Z : K) : K := ((-1 : K)*v^12*N^4)+((1 : K)*v^16*N^6*Z^1)+((1 : K)*v^18*N^8)+((-1 : K)*v^22*N^10*Z^1)
def value9 (v N Z : K) : K := numerator9 v N Z / denominator9 v N Z
def numerator10 (v N Z : K) : K := ((32 : K)*Z^1)+((-48 : K)*Z^2)+((-32 : K)*v^2*Z^1)+((48 : K)*v^2*Z^2)+((-32 : K)*v^2*N^2)+((16 : K)*v^2*N^2*Z^1)+((48 : K)*v^2*N^2*Z^2)+((32 : K)*v^4*N^2)+((-32 : K)*v^4*N^2*Z^1)+((-16 : K)*v^4*N^2*Z^2)+((32 : K)*v^4*N^4)+((-48 : K)*v^4*N^4*Z^1)+((16 : K)*v^6*N^2*Z^1)+((-32 : K)*v^6*N^2*Z^2)+((-16 : K)*v^6*N^4)+((32 : K)*v^6*N^4*Z^1)+((-32 : K)*v^6*N^4*Z^2)+((-16 : K)*v^8*N^4)+((16 : K)*v^8*N^4*Z^1)+((32 : K)*v^8*N^4*Z^2)+((-16 : K)*v^8*N^6)+((32 : K)*v^8*N^6*Z^1)+((16 : K)*v^10*N^6)+((-32 : K)*v^10*N^6*Z^1)
def denominator10 (v N Z : K) : K := ((16 : K)*v^7*N^4)+((-32 : K)*v^7*N^4*Z^1)+((-16 : K)*v^11*N^6)+((16 : K)*v^11*N^6*Z^1)+((32 : K)*v^11*N^6*Z^2)+((-16 : K)*v^13*N^8)+((32 : K)*v^13*N^8*Z^1)+((16 : K)*v^15*N^8*Z^1)+((-32 : K)*v^15*N^8*Z^2)+((16 : K)*v^17*N^10)+((-16 : K)*v^17*N^10*Z^1)+((-32 : K)*v^17*N^10*Z^2)+((-16 : K)*v^21*N^12*Z^1)+((32 : K)*v^21*N^12*Z^2)
def value10 (v N Z : K) : K := numerator10 v N Z / denominator10 v N Z
def numerator11 (v N Z : K) : K := ((1 : K)*Z^1)+((-1 : K)*v^2*N^2)+((-2 : K)*v^2*N^2*Z^1)+((-1 : K)*v^4*N^2*Z^1)+((2 : K)*v^4*N^4)+((1 : K)*v^4*N^4*Z^1)+((1 : K)*v^6*N^4)+((3 : K)*v^6*N^4*Z^1)+((-1 : K)*v^6*N^6)+((-3 : K)*v^8*N^6)+((-3 : K)*v^8*N^6*Z^1)+((3 : K)*v^10*N^8)+((1 : K)*v^10*N^8*Z^1)+((-1 : K)*v^12*N^10)
def denominator11 (v N Z : K) : K := ((-1 : K)*v^18*N^10)+((1 : K)*v^22*N^12*Z^1)
def value11 (v N Z : K) : K := numerator11 v N Z / denominator11 v N Z
def numerator12 (v N Z : K) : K := ((1 : K)*Z^1)+((-1 : K)*v^2*N^2)+((-2 : K)*v^2*N^2*Z^1)+((-1 : K)*v^4*N^2*Z^1)+((2 : K)*v^4*N^4)+((1 : K)*v^4*N^4*Z^1)+((1 : K)*v^6*N^4)+((2 : K)*v^6*N^4*Z^1)+((-1 : K)*v^6*N^6)+((-2 : K)*v^8*N^6)+((-1 : K)*v^8*N^6*Z^1)+((1 : K)*v^10*N^8)
def denominator12 (v N Z : K) : K := ((-1 : K)*v^22*N^12)+((1 : K)*v^26*N^14*Z^1)
def value12 (v N Z : K) : K := numerator12 v N Z / denominator12 v N Z
def numerator13 (v N Z : K) : K := ((-16 : K)*Z^1)+((16 : K)*Z^2)+((16 : K)*v^2*N^2)+((-16 : K)*v^2*N^2*Z^2)+((-16 : K)*v^4*N^4)+((16 : K)*v^4*N^4*Z^1)
def denominator13 (v N Z : K) : K := ((16 : K)*v^14*N^8)+((-32 : K)*v^14*N^8*Z^1)+((-16 : K)*v^18*N^10*Z^1)+((32 : K)*v^18*N^10*Z^2)
def value13 (v N Z : K) : K := numerator13 v N Z / denominator13 v N Z
def numerator14 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*N^2)+((1 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^2*Z^1)+((-1 : K)*v^4*N^4)+((-1 : K)*v^6*N^4)+((-1 : K)*v^6*N^4*Z^1)+((1 : K)*v^8*N^6)
def denominator14 (v N Z : K) : K := ((-1 : K)*v^14*N^8)+((1 : K)*v^18*N^10*Z^1)
def value14 (v N Z : K) : K := numerator14 v N Z / denominator14 v N Z
def numerator15 (v N Z : K) : K := ((-16 : K)*Z^1)+((16 : K)*Z^2)+((16 : K)*v^2*N^2)+((-16 : K)*v^2*N^2*Z^2)+((-16 : K)*v^4*N^4)+((16 : K)*v^4*N^4*Z^1)+((16 : K)*v^6*N^4*Z^1)+((-16 : K)*v^6*N^4*Z^2)+((-16 : K)*v^8*N^6)+((16 : K)*v^8*N^6*Z^2)+((16 : K)*v^10*N^8)+((-16 : K)*v^10*N^8*Z^1)
def denominator15 (v N Z : K) : K := ((16 : K)*v^18*N^10)+((-32 : K)*v^18*N^10*Z^1)+((-16 : K)*v^22*N^12*Z^1)+((32 : K)*v^22*N^12*Z^2)
def value15 (v N Z : K) : K := numerator15 v N Z / denominator15 v N Z
def numerator16 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*N^2)+((1 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^2*Z^1)+((-1 : K)*v^4*N^4)+((-1 : K)*v^6*N^4)+((-1 : K)*v^8*N^6*Z^1)+((-1 : K)*v^10*N^6*Z^1)+((1 : K)*v^10*N^8)+((1 : K)*v^12*N^8)+((1 : K)*v^12*N^8*Z^1)+((-1 : K)*v^14*N^10)
def denominator16 (v N Z : K) : K := ((-1 : K)*v^18*N^10)+((1 : K)*v^22*N^12*Z^1)
def value16 (v N Z : K) : K := numerator16 v N Z / denominator16 v N Z
def numerator17 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*N^2)+((2 : K)*v^2*N^2*Z^1)+((1 : K)*v^4*N^2*Z^1)+((-2 : K)*v^4*N^4)+((-1 : K)*v^4*N^4*Z^1)+((-1 : K)*v^6*N^4)+((-2 : K)*v^6*N^4*Z^1)+((1 : K)*v^6*N^6)+((-1 : K)*v^6*N^6*Z^1)+((2 : K)*v^8*N^6)+((3 : K)*v^8*N^6*Z^1)+((1 : K)*v^8*N^8)+((1 : K)*v^8*N^8*Z^1)+((-1 : K)*v^10*N^6*Z^1)+((-3 : K)*v^10*N^8)+((-2 : K)*v^10*N^8*Z^1)+((-1 : K)*v^10*N^10)+((1 : K)*v^12*N^8)+((1 : K)*v^12*N^8*Z^1)+((2 : K)*v^12*N^10)+((-1 : K)*v^14*N^10)
def denominator17 (v N Z : K) : K := ((1 : K)*v^18*N^10)+((-1 : K)*v^22*N^12*Z^1)+((-1 : K)*v^24*N^14)+((1 : K)*v^28*N^16*Z^1)
def value17 (v N Z : K) : K := numerator17 v N Z / denominator17 v N Z
def numerator18 (v N Z : K) : K := ((-1 : K)*Z^1)+((2 : K)*v^2*Z^1)+((1 : K)*v^2*N^2)+((1 : K)*v^2*N^2*Z^1)+((-1 : K)*v^4*Z^1)+((-2 : K)*v^4*N^2)+((-1 : K)*v^4*N^2*Z^1)+((-1 : K)*v^4*N^4)+((1 : K)*v^6*N^2)+((-1 : K)*v^6*N^2*Z^1)+((1 : K)*v^6*N^4)+((-1 : K)*v^6*N^4*Z^1)+((1 : K)*v^8*N^2*Z^1)+((1 : K)*v^8*N^4)+((2 : K)*v^8*N^4*Z^1)+((1 : K)*v^8*N^6)+((-1 : K)*v^10*N^4)+((-1 : K)*v^10*N^4*Z^1)+((-2 : K)*v^10*N^6)+((1 : K)*v^12*N^6)
def denominator18 (v N Z : K) : K := ((1 : K)*v^14*N^4)+((-1 : K)*v^18*N^6*Z^1)+((-1 : K)*v^20*N^8)+((1 : K)*v^24*N^10*Z^1)
def value18 (v N Z : K) : K := numerator18 v N Z / denominator18 v N Z
def numerator19 (v N Z : K) : K := ((-16 : K)*Z^1)+((16 : K)*Z^2)+((16 : K)*v^2*Z^1)+((-16 : K)*v^2*Z^2)+((16 : K)*v^2*N^2)+((-16 : K)*v^2*N^2*Z^2)+((-16 : K)*v^4*N^2)+((16 : K)*v^4*N^2*Z^2)+((-16 : K)*v^4*N^4)+((16 : K)*v^4*N^4*Z^1)+((16 : K)*v^6*N^4)+((-16 : K)*v^6*N^4*Z^1)
def denominator19 (v N Z : K) : K := ((-16 : K)*v^9*N^4)+((32 : K)*v^9*N^4*Z^1)+((16 : K)*v^13*N^6*Z^1)+((-32 : K)*v^13*N^6*Z^2)+((16 : K)*v^15*N^8)+((-32 : K)*v^15*N^8*Z^1)+((-16 : K)*v^19*N^10*Z^1)+((32 : K)*v^19*N^10*Z^2)
def value19 (v N Z : K) : K := numerator19 v N Z / denominator19 v N Z
def numerator20 (v N Z : K) : K := ((-1 : K)*Z^1)+((1 : K)*v^2*Z^1)+((1 : K)*v^2*N^2)+((1 : K)*v^2*N^2*Z^1)+((-1 : K)*v^4*N^2)+((-1 : K)*v^4*N^4)+((-1 : K)*v^6*N^2*Z^1)+((-1 : K)*v^6*N^4*Z^1)+((1 : K)*v^8*N^4)+((1 : K)*v^8*N^4*Z^1)+((1 : K)*v^8*N^6)+((-1 : K)*v^10*N^6)
def denominator20 (v N Z : K) : K := ((1 : K)*v^9*N^4)+((-1 : K)*v^13*N^6*Z^1)+((-1 : K)*v^15*N^8)+((1 : K)*v^19*N^10*Z^1)
def value20 (v N Z : K) : K := numerator20 v N Z / denominator20 v N Z
def row (v N Z : K) : Fin 130 → K := ![value0 v N Z,value0 v N Z,value1 v N Z,value1 v N Z,value0 v N Z,value0 v N Z,value1 v N Z,value1 v N Z,0,0,value1 v N Z,value1 v N Z,value1 v N Z,value1 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,value1 v N Z,value1 v N Z,value1 v N Z,value1 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,value1 v N Z,value1 v N Z,value1 v N Z,value1 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,0,0,0,0,value1 v N Z,value1 v N Z,value1 v N Z,value1 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,value2 v N Z,0,0,0,0,value3 v N Z,value3 v N Z,value3 v N Z,value3 v N Z,0,0,value4 v N Z,value4 v N Z,0,0,value5 v N Z,value5 v N Z,value6 v N Z,value6 v N Z,value7 v N Z,value7 v N Z,0,0,value8 v N Z,value8 v N Z,0,0,value5 v N Z,value5 v N Z,0,0,value9 v N Z,value9 v N Z,value6 v N Z,value6 v N Z,value7 v N Z,value7 v N Z,0,0,value10 v N Z,value10 v N Z,0,0,value11 v N Z,value11 v N Z,0,0,value12 v N Z,value12 v N Z,value13 v N Z,value13 v N Z,value14 v N Z,value14 v N Z,value15 v N Z,value15 v N Z,value16 v N Z,value16 v N Z,0,0,value17 v N Z,value17 v N Z,0,0,value12 v N Z,value12 v N Z,0,0,value18 v N Z,value18 v N Z,value13 v N Z,value13 v N Z,value14 v N Z,value14 v N Z,value15 v N Z,value15 v N Z,value16 v N Z,value16 v N Z,0,0,0,0,value19 v N Z,value19 v N Z,value20 v N Z,value20 v N Z]
theorem value0_binding (v N Y Z : K) : value0 v N Z =
    PhysicalSecondLocal00Data811.p5 v N Y Z / PhysicalSecondLocal00Data811.p6 v N Y Z := by
  unfold value0 numerator0 denominator0 PhysicalSecondLocal00Data811.p5 PhysicalSecondLocal00Data811.p6
  congr 1 <;> ring
#print axioms value0_binding
theorem value1_binding (v N Y Z : K) : value1 v N Z =
    PhysicalSecondLocal00Data811.p8 v N Y Z / PhysicalSecondLocal00Data811.p9 v N Y Z := by
  unfold value1 numerator1 denominator1 PhysicalSecondLocal00Data811.p8 PhysicalSecondLocal00Data811.p9
  congr 1 <;> ring
#print axioms value1_binding
end
end JonesRec.Holonomic.PhysicalSecondQuotientRow811
