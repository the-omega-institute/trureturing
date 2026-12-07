using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Lattices.Golay;

internal sealed class TwoAnchorInverseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform sparse reconstruction from two anchors",
        H("Uniform sparse reconstruction from two anchors"),
        Blocks(
            Node("claim-1", "delta", "The terminal anchor determinant",
                "Over an arbitrary field put Delta=(a-b)^2+4b^2. The two terminal rows act by F0=((a-b,2b),(-2b,a-b)). No characteristic-zero hypothesis is imposed on the uniform reconstruction.", DescribeRole.Definition),
            Node("claim-2", "anchorInverse", "Invert the two anchors first",
                "Given anchor measurements u,v, the recovered coordinates are ((a-b)u-2bv)/Delta and (2bu+(a-b)v)/Delta. This is an explicit algebraic inverse of F0.", DescribeRole.Definition),
            Node("claim-3", "forward", "The typed exterior coefficient measurements",
                "There are 2m-2 ordinary groups. A group has two terminal anchor coordinates, a singleton exactly when its index is even, and two coordinates for every later nonterminal frame. The pair type requires floor(t/2)<c<m-1. The singleton measurement is ax+ell. A later pair has measurements ax+by+ell and -bx+by+ell, where ell is the common final-frame contribution. The one final measurement is a times the final coefficient, minus a times the first group's first anchor coefficient, minus b times the second group's first anchor coefficient. TwoAnchorLeech checks the row and column indexing against the original six-tetrad literal support family.", DescribeRole.Definition),
            Node("claim-4", "inverse", "The sparse reconstruction formula",
                "Recover both anchors of each group with F0 inverse and put ell=(a,b) dot the recovered anchors. The singleton is (u-ell)/a. Each later pair is u-v and u+(a/b)v-ell/b. Finally recover w/a plus the first group's first anchor plus (b/a) times the second group's first anchor. Divisions by b occur only in the later-pair constructor, whose type is empty for m=2.", DescribeRole.Definition),
            Node("claim-5", "inverse_forward", "Left inverse in every dimension",
                "For every field, m at least two, a+b=1, nonzero a and Delta, and either m=2 or nonzero b, reconstruction after measurement is the identity on every coefficient vector. The proof eliminates the anchors, singleton and pairs, then the final coupling. It is a symbolic proof for unbounded m, with no finite inverse certificates.", DescribeRole.Theorem),
            Node("claim-6", "forward_inverse", "Right inverse on arbitrary measurements",
                "Under exactly the same hypotheses, measuring the reconstructed vector returns every original measurement. In particular arbitrary measurements are attainable, and m=2 permits b=0.", DescribeRole.Theorem),
            Node("claim-7", "equiv", "The resulting linear equivalence",
                "The forward measurements form a linear equivalence of the full typed coefficient space with the measurement space. Its inverse function is precisely the displayed sparse reconstruction. The source does not assert a determinant formula or a sharp complex norm; these are separate quantitative claims. Physical probe scalar factors and the Fock metric require their own normalization bridges.", DescribeRole.Definition))));

    private static DocumentBlock Node(string id, string declaration, string heading, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(heading),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
