using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.CompactModulus;

internal sealed class CompactModulusNamedExamplesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/CompactModulus/NamedExamples";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/kasyanov2026compactmoduli");
    private static readonly LibraryNoteRef Gabriyelyan = LibraryNoteRef.Create("D5/L/Analysis/gabriyelyan2018schur");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two Banach spaces named in Problem 1 have the same triangular pairing table.",
        H("The compact-modulus counterexamples on c₀ and L¹(0,1)"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("czero"),
                DeclarationHandle.Create(Module + ".CZero"),
                H("The space c₀"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the real continuous functions on the discrete natural numbers vanishing at infinity, with the supremum norm."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("coordinate"),
                DeclarationHandle.Create(Module + ".coordinate"),
                H("Coordinate evaluation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The jth coordinate evaluation has operator norm at most one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("prefixones"),
                DeclarationHandle.Create(Module + ".prefixOnes"),
                H("Finite prefixes of ones"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The mth test vector is one through index m and zero afterwards. Its supremum norm is at most one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("czerooperator"),
                DeclarationHandle.Create(Module + ".cZeroOperator"),
                H("The operator on c₀"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the common rank-one operator with the coordinate evaluations, δ equal to one, and the zero detecting functional."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("czero-counterexample"),
                DeclarationHandle.Create(Module + ".cZero_counterexample"),
                H("Failure on c₀"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Evaluation against the finite prefixes gives ones through the prefix and zeros afterwards. Every sequence in c₀ tends to zero, so some coordinate lies below one. The common operator is weakly continuous into the dual norm and violates the extended estimate on the unit ball."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("unitintervalmeasure"),
                DeclarationHandle.Create(Module + ".unitIntervalMeasure"),
                H("Measure on the open unit interval"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Restrict Lebesgue measure on the real line to the open interval (0,1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("intervall1"),
                DeclarationHandle.Create(Module + ".IntervalL1"),
                H("The space L¹(0,1)"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the real Mathlib Lp space for exponent one and the restricted Lebesgue measure."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dyadicindicator"),
                DeclarationHandle.Create(Module + ".dyadicIndicator"),
                H("Dyadic test vectors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For each m take the indicator of [2 to the power −(m+1), 2 to the power −m) multiplied by 2 to the power m+1. The dyadic intervals are disjoint and every test vector has L¹ norm one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("initialintegral"),
                DeclarationHandle.Create(Module + ".initialIntegral"),
                H("Dyadic initial integrals"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The jth functional is integration over (0, 2 to the power −j). Integration is a continuous linear functional on the actual L¹ classes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("intervall1operator"),
                DeclarationHandle.Create(Module + ".intervalL1Operator"),
                H("The operator on L¹(0,1)"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the common rank-one operator with the dyadic initial integrals, δ equal to one, and the zero detecting functional."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("intervall1-counterexample"),
                DeclarationHandle.Create(Module + ".intervalL1_counterexample"),
                H("Failure on L¹(0,1)"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source, Gabriyelyan),
                Blocks(
                    Paragraph(Text("The support of test vector m is contained in the jth integration interval for j at most m, and is disjoint from it for larger j. Integration gives exactly one and zero respectively. For every L¹ function the initial integrals tend to zero by absolute continuity of the integral.")),
                    Paragraph(Text("The common rank-one map is weakly continuous into the dual norm and violates the extended estimate on the unit ball. Gabriyelyan’s Lemma 2.5 gives a related obstruction via weak functional boundedness of sequences equivalent to the ℓ¹ basis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("named-spaces"),
                DeclarationHandle.Create(Module + ".named_spaces"),
                H("Both named spaces fail the universal property"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The two operators give negative answers for c₀ and L¹(0,1) with the sequential convention of the paper and its compact seminorm and modulus."))),
                DescribeRole.Theorem))));
}
