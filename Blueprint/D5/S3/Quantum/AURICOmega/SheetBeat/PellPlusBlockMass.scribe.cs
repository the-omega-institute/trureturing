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
            StatementSource.FromLean(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "For the row 1 or row 2 last pinch, c is retention and z is the retained coefficient used in the trace weights (1 ± cz)/2. "
                + "The scalar hypotheses make both normalizers positive and let the squared plus trace be bounded above and the squared minus trace below. "
                + "The two inequalities supply the mass cap in Quantum Geometry, Appendix J.5, once the block trace weights and purity bounds have been established."))),
            DescribeRole.Theorem))));
}
