using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.AbsolutePPT;

internal sealed class RealProductFlatTransposeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Second-factor partial transpose for flat real product readouts.",
        H("Partial transpose of a real product-flat Gram"),
        Blocks(Describe.Lean(
            DescribeId.Create("real-flat-partial-transpose"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/Entanglement/AbsolutePPT/RealProductFlatTranspose.partialTranspose_ofReal_flat_gram"),
            H("The second-factor partial transpose reflects the raw Gram about the identity"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Take a real symmetric matrix C on any finite pair of input carriers. " +
                    "Assume its quadratic value on every real product vector is the product " +
                    "of the squared input norms. Complexify C entrywise and transpose the second " +
                    "factor. The resulting matrix is twice the identity minus C.")),
                Paragraph(Text(
                    "Subtract the identity so the quadratic values vanish. Polarize in the first " +
                    "factor, using matrix symmetry, and then in the second. The second polarization " +
                    "pairs entries with opposite signs after the second-factor index swap."))),
            DescribeRole.Theorem))));
}
