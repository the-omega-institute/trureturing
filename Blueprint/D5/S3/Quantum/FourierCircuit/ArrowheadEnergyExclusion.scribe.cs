using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class ArrowheadEnergyExclusionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic arrowhead chart cannot meet paired Fourier flatness",
        H("The cyclic arrowhead chart cannot meet paired Fourier flatness"), Blocks(
            Describe.Lean(DescribeId.Create("actual-fourier-born-exclusion"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/ArrowheadEnergyExclusion.actual_fourier_Born_exclusion"),
                H("An original site pair fails the paired three-mode Fourier test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the three literal cyclic arrowhead Gram matrices in any real orthogonal site frame with simultaneous unit diagonals, the sharp shear and rank-two Bell inequalities force total edge energy above 45/8. At least one original site pair then has energy above 15/16. In that pair the measured three-sector dot profile has sum zero, and one of its signed Heron polynomials is below minus 33/256. Equal Fourier norms in both physical overlap arrays would make both signed polynomials nonnegative, a contradiction. Neither a literal site orbit nor particular choices of overlap phases are assumed. The sharp shear and Bell inequalities are inputs; extracting the cyclic arrowheads and paired overlaps in an unrestricted MUB configuration is not asserted."))), DescribeRole.Theorem))));
}
