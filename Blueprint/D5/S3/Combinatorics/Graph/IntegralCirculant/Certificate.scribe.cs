using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class CertificateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/Certificate.";
    private static readonly LibraryNoteRef So = LibraryNoteRef.Create("D5/L/Fourier/so2006integralcirculant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A verified strict ordering of moment vectors makes the ordinary multiset injective on the mask domain.",
        H("Soundness of packed moment certificates"), Blocks(
            Describe.Lean(DescribeId.Create("key-of-multiset-eq"), DeclarationHandle.Create(Prefix + "key_of_multiset_eq"),
                H("Moments of the expanded multiset"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For arbitrary natural numbers p, q, r and mask indices a, b, equality of the expanded integer multisets from rows(p,q,r,a) and rows(p,q,r,b) implies equality of the key vectors. Each key consists of the spectral power sums of degrees 2, 3, 4 and 5, with each row value repeated according to its row weight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("spectrum-injective-of-blocks"), DeclarationHandle.Create(Prefix + "spectrum_injective_of_blocks"),
                H("From checked blocks to mask injectivity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("For arbitrary natural p, q, r and packed ordering, let data be a list of triples of natural numbers. Assume data equals the packed rows of rowData(p,q,r), all row partials fit, and each block k from 0 through 15 passes checkFastBlock at offset 128k with length 128 for k below 15 and 127 for k equal to 15. Then any two masks a,b below 2048 with equal expanded integer spectrum multisets are equal. Strict adjacent comparison of the four moment keys gives 2048 distinct keys and distinct mask indices, hence the packed permutation covers the mask domain. At order 315 = 3² · 5 · 7, the certificate data contain the packed ordering witness315 and a proof that all sixteen blocks pass. The 45t proof consumes those fields in the branch t = 7. Soundness gives the mask injectivity used to recover the divisor set."))), DescribeRole.Theorem)), []));

}
