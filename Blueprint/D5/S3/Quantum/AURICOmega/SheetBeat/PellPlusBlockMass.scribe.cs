using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class PellPlusBlockMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace weights and one-sided purity bounds control the normalized plus-block mass after squaring and its square.",
        H("The plus-block mass after the Pell last pinch"),
        Blocks(Describe.Lean(
            DescribeId.Create("plus-block-mass-after-square-bounds"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/PellPlusBlockMass.plusBlockMassAfterSquare_bounds"),
            H("Upper bounds for the normalized plus-block mass and its square"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "For the row 1 or row 2 last pinch, c is retention and z is the retained coefficient used in the trace weights (1 ± cz)/2. "
                + "Assume 0 ≤ c < 1, z ≤ 1, plus purity in [0,1], and minus purity at least 1/2. Multiply each squared trace weight by its respective purity. The normalized plus mass is the plus term divided by the sum of the two terms. It is at most 2(1 + cz)² / [2(1 + cz)² + (1 − cz)²], and its square is at most the square of that bound. "
                + "The two inequalities supply the mass cap in Quantum Geometry, Appendix J.5, once the block trace weights and purity bounds have been established."))),
            DescribeRole.Theorem))));
}
