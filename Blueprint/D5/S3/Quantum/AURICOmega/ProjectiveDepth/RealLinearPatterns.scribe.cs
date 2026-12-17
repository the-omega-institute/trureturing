using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class RealLinearPatternsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/RealLinearPatterns";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational realizations of finite real zero patterns", H("Rational realizations of finite real zero patterns"), Blocks(
            Describe.Lean(DescribeId.Create("rational-linear-pattern"),
                DeclarationHandle.Create(Owner + ".rational_real_linear_zero_pattern"),
                H("Preserve all zero and nonzero tests"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("For rational linear forms, the rational common kernel of the vanishing tests contains a point outside all remaining hyperplanes. The proof uses Mathlib’s linear dual results and a finite-line avoidance argument."))),
                DescribeRole.Theorem))));
}
