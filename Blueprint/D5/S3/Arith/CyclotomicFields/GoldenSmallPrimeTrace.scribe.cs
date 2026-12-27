using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class GoldenSmallPrimeTraceDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CyclotomicFields/GoldenSmallPrimeTrace";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Golden small-prime scalar trace ingredients",
        H("Dyadic signed square fibres and the ramified fifth-step threshold"), Blocks(
            Describe.Lean(DescribeId.Create("odd-square-mod-eight"),
                DeclarationHandle.Create(Gid + ".odd_square_mod_eight"),
                H("Every signed odd square is one modulo eight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary integer a, eight divides (2a+1) squared minus one. Splitting a according to its residue modulo two gives an explicit integral quotient in either case. This is the base necessity of the dyadic unit-square chart, including signed representatives."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-next-bit-toggle"),
                DeclarationHandle.Create(Gid + ".dyadic_next_bit_toggle"),
                H("A half-period shift toggles the next square bit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every integer a and natural n, adding 4 times 2 to the power n to the odd integer 2a+1 changes its square by 8 times 2 to the power n modulo 16 times 2 to the power n. At q=n+3 this is the half-period shift by 2^(q-1) toggling the next digit of the square modulo 2^(q+1). The proof supplies the exact congruence quotient by polynomial expansion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-next-bit-preserve"),
                DeclarationHandle.Create(Gid + ".dyadic_next_bit_preserve"),
                H("A full-period shift preserves the next square bit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary integer u and natural n, adding 8 times 2 to the power n to u preserves its square modulo 16 times 2 to the power n. At q=n+3, the two lifts differing by 2^q therefore have equal square modulo 2^(q+1). No oddness assumption is needed for this identity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-half-factor-collision"),
                DeclarationHandle.Create(Gid + ".dyadic_half_factor_collision"),
                H("Opposite-parity factors isolate the full dyadic divisor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any signed integers a,b and natural n, the power 2^n divides (a-b)(a+b+1) exactly when it divides one of the two factors. Since the factors have opposite parity, one is coprime to two, and hence to each power of two. Cancellation of that factor proves the forward direction, and either divisibility gives the reverse direction, including n=0."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-odd-square-collision"),
                DeclarationHandle.Create(Gid + ".dyadic_odd_square_collision"),
                H("Exact collision classes of two signed odd squares"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At precision 2^(n+2) for any natural n, two odd integers 2a+1 and 2b+1 have congruent squares exactly when their difference or their sum is divisible by 2^(n+1). Factoring the difference of squares and using the half-factor collision theorem proves the equivalence. For precision q>=3 this gives the congruence characterization underlying the four-root classes, not their actual finite histogram or a native subgroup-exhaustion statement."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ramified-fifth-odd-threshold"),
                DeclarationHandle.Create(Gid + ".ramified_fifth_odd_threshold"),
                H("The literal ramified fifth odd-coefficient step adds exactly one digit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary signed integers k,V and natural n, put U=1+5k. The literal fifth-power odd-coordinate expression 5V times (U^4+10U^2V^2+5V^4) is divisible by 5^(n+1) exactly when V is divisible by 5^n. The parenthesized factor is one modulo five by direct expansion, so exact coprime cancellation applies after removing the leading factor five. This proves the scalar fifth-step threshold, including V=0, not a full orbit-order or norm-one chart theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyadic-trace-cross-congruence"),
                DeclarationHandle.Create(Gid + ".dyadic_trace_cross_congruence"),
                H("Exact cross-congruence of the literal Cayley trace-gap chart"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let m,x,y,t,u be signed integers. If t(1-5x^2) is congruent to 20x^2 modulo m and u(1-5y^2) is congruent to 20y^2 modulo m, then (t-u)(1-5x^2)(1-5y^2) is congruent to 20(x^2-y^2) modulo m. Multiply the two input congruences by the opposite denominators and subtract. No denominator is divided out; the identity holds at arbitrary moduli without assuming units.")),
                    Paragraph(Text("These seven native scalar ingredients support the written fixed-golden all-prime histogram extension, including dyadic unit-root lifting and the ramified prime-five coefficient threshold. The full unit-root cardinalities, finite chart bijections and actual subgroup exhaustion, trace histograms and all-prime orbit assembly remain written results. This module proves neither a physical marked-carrier identification nor existence or nonexistence of Wall-Sun-Sun primes."))),
                DescribeRole.Theorem))));
}
