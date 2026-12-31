using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.LocalDold;

internal sealed class Tribonacci163ExactValuationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/LocalDold/Tribonacci163ExactValuation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact elementary 163-adic valuation for the protected Tribonacci sequence",
        H("All positive natural indices at the unresolved prime 163"), Blocks(
            Paragraph(Text("Bilu, Luca, Nieuwveld, Ouaknine and Worrell, Mathematics of Computation 93 (2024), 1333-1353, DOI 10.1090/mcom/3893, Section 9, leave the prime 163 case undecided. In contrast to the finite p-adic interpolation inputs, this module proves the complete valuation identity for each positive natural index of the actual protected recurrence. An exact scalar binomial argument on the literal integer companion removes the need for analytic interpolation. The all-integer paper proof remains separate where no protected negative-index Tribonacci sequence is available. This is one specific-prime resolution, not a proof of the general conjecture.")),
            Describe.Lean(DescribeId.Create("istep-action"),
                DeclarationHandle.Create(Prefix + "istep_action"),
                H("The exact integer companion step"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every integer triple, the integer recurrence step is exactly multiplication by the literal 3 by 3 companion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("istate-action"),
                DeclarationHandle.Create(Prefix + "istate_action"),
                H("The exact integer companion powers"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The n-fold integer triple step equals actual matrix multiplication by the companion power, without assuming a p-adic analytic interpolation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("istate-protected"),
                DeclarationHandle.Create(Prefix + "istate_protected"),
                H("The protected nonnegative Tribonacci state"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual natural Tribonacci recurrence from initial 0,1,1 equals the integer triple iteration at every nonnegative index."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("protected-companion"),
                DeclarationHandle.Create(Prefix + "protected_companion"),
                H("Actual natural Tribonacci values"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first coordinate of the literal integer companion power applied to the initial seed is exactly the protected natural-index Tribonacci value."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("companion54-integer"),
                DeclarationHandle.Create(Prefix + "companion54_integer"),
                H("Literal integer 54-step decomposition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The complete integer companion matrix raised to 54 equals 163 times the explicit integer matrix E163 plus 58 times the identity matrix. All three exact columns are computed, not merely their reduction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchor-seed-checks"),
                DeclarationHandle.Create(Prefix + "anchorSeed_checks"),
                H("Four finite shifted seeds and unit slopes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Offsets 0,1,4,17 have respective integer triples (0,1,1),(0,0,1),(0,-1,1),(0,56,-47), all first coordinate zero. Applying the companion as many times as the offset gives the original seed. The first coordinate of E163 applied to each is a unit modulo 163."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchor-seed-action"),
                DeclarationHandle.Create(Prefix + "anchorSeed_action"),
                H("The exact shifted-state bridge"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each of the four permitted offsets, multiplication of its integer seed by the corresponding companion power returns the actual initial seed; these are finite shifts, not a separate claimed native integer sequence."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchored-exact-valuation"),
                DeclarationHandle.Create(Prefix + "anchored_exact_valuation"),
                H("Exact valuation on each of the four residue classes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive natural n and permitted offset d with 54 dividing n+d, the 163-adic valuation of the actual protected Tribonacci is one plus the 163-adic valuation of n+d. The commuting scalar-plus-matrix binomial expansion has zero constant-coordinate term; its first term has exact valuation, and every higher term has strictly greater valuation by the exact binomial coefficient relation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("periodic163"),
                DeclarationHandle.Create(Prefix + "periodic163"),
                H("Actual finite modular period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The modular companion recurrence from its literal seed has period 162 modulo 163, on all natural indices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tribonacci163-zero-iff-offset"),
                DeclarationHandle.Create(Prefix + "tribonacci163_zero_iff_offset"),
                H("Exact modular zero classification"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every natural index, the protected Tribonacci value is divisible by 163 precisely on the four offset classes modulo 54. This follows from the complete prior finite zero-chart census and the actual modular period."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tribonacci163-other-charts"),
                DeclarationHandle.Create(Prefix + "tribonacci163_other_charts"),
                H("Exact zero valuation away from all four classes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If none of the four permitted offsets makes n+d divisible by 54, the actual natural Tribonacci value has 163-adic valuation zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tribonacci163-exact-valuation"),
                DeclarationHandle.Create(Prefix + "tribonacci163_exact_valuation"),
                H("Complete exact valuation formula for every positive natural index"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive natural n, valuation at 163 is one plus valuation of n, n+1, n+4, or n+17 on the respective four congruence classes modulo 54, and zero otherwise. Thus the original integer-center valuation question is settled for the native positive-natural sequence at this prime. The separate paper proof covers all integer indices with extended valuation at zero; this Lean endpoint does not claim a native negative-index extension."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tribonacci163-zero-at-zero"),
                DeclarationHandle.Create(Prefix + "tribonacci163_zero_at_zero"),
                H("The actual zero index"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual protected Tribonacci value at index zero is zero. This endpoint separates the extended valuation used in the paper from Lean padicValNat's convention at zero."))), DescribeRole.Theorem)
        )));
}
