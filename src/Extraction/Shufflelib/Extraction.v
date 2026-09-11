From Stdlib Require Import Extraction
ExtrOcamlBasic ExtrOcamlNativeString
ExtrOcamlZBigInt ExtrOcamlNatBigInt.
From Examples Require Import ShuffleExample.
Extraction Blacklist String List Nat Ascii Byte Decimal.
Set Extraction Output Directory ".".
Separate Extraction ShuffleExample.
