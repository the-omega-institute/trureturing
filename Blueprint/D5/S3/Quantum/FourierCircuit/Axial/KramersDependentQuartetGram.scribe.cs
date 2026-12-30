using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit.Axial;
internal sealed class KramersDependentQuartetGramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "KramersDependentQuartetGram", H("Exact dependent quartet planar Gram reconstruction"), Blocks(
            Describe.Lean(DescribeId.Create("example56-plus-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.example56_plus_gram"),
                H("The published three-parameter family has the forced plus Gram"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With explicit real normalization constants and the planar cubic-root direction, the literal complex and transverse plus-component rows of Chterental–Đoković Example 5.6 have the stated six Gram edges. The proof uses the actual protected firstRelative and secondRelative definitions for quaternion component multiplication, with zero padding only outside the two-dimensional plus space."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("forced-planar-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.forced_planar_gram"),
                H("Two Gram-square identities determine all remaining planar entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given the three indicated unit planar axes and the literal real and transverse offdiagonal Gram-square identities, the remaining entries are forced by a unit planar parameter. The parameter is constructed explicitly, with all sign and collinear cases included."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reconstruct-planar-gram"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/Axial/KramersDependentQuartetGram.reconstruct_planar_gram"),
                H("Every supplied planar reflected Gram agrees with the published family"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The terminal theorem composes the actual six-edge Gram computation and forced planar parameter reconstruction. The geometric proof that a dependent quartet admits a common row-swap, its four imaginary Gram vectors lie in one plane, and equality of their Gram gives a common quaternionic unitary equivalence are written mathematics, not further native claims. The original family is credited to Chterental and Đoković; the full all-dependent classification is a scoped contribution to their Problem 6.3, not an unrestricted quaternionic or complex MUB exclusion."))), DescribeRole.Theorem)
        )));
}
