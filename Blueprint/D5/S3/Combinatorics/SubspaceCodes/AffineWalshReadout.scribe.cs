using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;
internal sealed class AffineWalshReadoutDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact weighted Fourier readout over the affine relation code.",
        H("Affine relation codes and weighted Fourier readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-relation-annihilator"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.readout_iff"),
                H("Identify the full affine evaluation code"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjoining a constant coordinate to the label map makes its kernel exactly the coefficient vectors of affine relations. A functional on the coefficient space is the restriction of an ambient affine functional precisely when it annihilates those relations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-fourier-affine-code"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/AffineWalshReadout.weightedWalsh_code"),
                H("Cancel affine lift multiplicities in a weighted Fourier row"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every affine evaluation has the same number of lifts. The extra constant coordinate multiplies a row by one common sign, which disappears under absolute value. Thus the weighted row magnitude can be read on the affine evaluation code, for arbitrary weights and a multiplicative character of unit magnitude."))),
                DescribeRole.Theorem))));
}
