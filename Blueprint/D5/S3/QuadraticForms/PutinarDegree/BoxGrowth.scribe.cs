using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.PutinarDegree;

internal sealed class BoxGrowthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/PutinarDegree/BoxGrowth.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/baldikocvara2026conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponential degree exclusion",
        H("Exponential degree exclusion"), Blocks(
            Describe.Lean(DescribeId.Create("box-growth-box-growth-index"),
                DeclarationHandle.Create(Prefix + "boxGrowthIndex"),
                H("Discrete scale"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each real ε the index is max(1, ⌈1/ε⌉₊), with natural ceiling."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("box-growth-box-growth-index-one-div"),
                DeclarationHandle.Create(Prefix + "box_growth_index_one_div"),
                H("Reciprocal-integer index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each natural n ≥ 1, evaluating the scale at ε = 1/n gives exactly n."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("box-growth-box-growth-shift"),
                DeclarationHandle.Create(Prefix + "boxGrowthShift"),
                H("Fixed positive shift selection"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At each natural n take one half of the smaller of one and a chosen positive exclusion threshold for the cap 2ⁿ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("box-growth-box-growth-shift-spec"),
                DeclarationHandle.Create(Prefix + "box_growth_shift_spec"),
                H("Positive shifts excluding exponential degree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural n the chosen shift is strictly positive and at most one, and for every real ε the box polynomial with that shift has no SOS certificate at cap 2ⁿ. Restriction to the top face would contradict the fixed-degree exclusion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("box-growth-box-growth-no-certificate"),
                DeclarationHandle.Create(Prefix + "box_growth_no_certificate"),
                H("All smaller degree caps also fail"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every real ε and natural d ≤ 2 to the power boxGrowthIndex ε, the corresponding selected box polynomial has no degree-d certificate, by monotonicity of the full weighted degree cap."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("box-growth-box-growth-no-power-bound"),
                DeclarationHandle.Create(Prefix + "box_growth_no_power_bound"),
                H("Failure of every power bound at arbitrarily small parameters"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every real C,a,r > 0 there is an ε with 0 < ε < r such that every natural cap d at most C times the exact BHC condition number of the selected polynomial to power a fails to certify it. Take ε = 1/n for sufficiently large n. The conditioning bound is 4n at the chosen shift, and 2ⁿ exceeds C(4n)ᵃ."))),
                DescribeRole.Theorem))));
}
