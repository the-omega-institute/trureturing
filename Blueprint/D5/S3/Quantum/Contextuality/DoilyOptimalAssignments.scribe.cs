using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Contextuality;

internal sealed class DoilyOptimalAssignmentsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Contextuality/DoilyOptimalAssignments";
    private static readonly LibraryNoteRef Muller = LibraryNoteRef.Create(
        "D5/L/QuantumContext/mullersanigagiorgettideboutrayholweck2022doilies");
    private static readonly LibraryNoteRef Li = LibraryNoteRef.Create(
        "D5/L/QuantumContext/liguptaganesh2026hyperbolicquadric");

    private static Formula ClassificationStatement
    {
        get
        {
            var s = F.Id("s");
            var bits = new Formula.Apply(F.Id("Bits"), [D(1, 5)]);
            var mismatch = new Formula.Apply(F.Id("mismatch"), [s]);
            var claim = new Formula.Apply(F.Id("Classification"), [s, mismatch]);
            return Seq(Forall, Sp, Open, s, Colon, Sp, bits, Close, Comma, Sp, claim);
        }
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every ruling is the exact violated set of 32 labeled assignments in the single Pauli doily.",
        H("Quantum Geometry §10.4.2. Optimal assignments in the Pauli doily"),
        Blocks(
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Attainable mismatch patterns and optimal labeled valuations"),
                StatementSource.FromAuthor(Disp(ClassificationStatement)), AssessedProvenance.FromRepo(Muller, Li),
                Blocks(
                    Paragraph(Text(
                        "Label the points by the fifteen edges of K6 and the contexts by its "
                        + "fifteen perfect matchings. A cut into two triples gives the grid of "
                        + "its six crossing matchings. Fixing a vertex on the indexed side "
                        + "identifies the ten unordered cuts. The two rulings of each grid "
                        + "consist of three pairwise edge-disjoint matchings each.")),
                    Paragraph(Text(
                        "Let A sum point bits along each matching and let G sum context bits "
                        + "over each grid. Each point occurs an even number of times in every "
                        + "grid, so GA = 0. The checked binary splittings give ker G = im A "
                        + "and five free coordinates for ker A. The point space is the product "
                        + "of ker G and this five-bit space. Consequently ker G has size 1024. "
                        + "For Gs = 1, translation by s identifies the grid-odd vectors with "
                        + "ker G. Every such vector is s + Ax, and translation by any one "
                        + "preimage identifies its entire fiber with ker A, of size 32.")),
                    Paragraph(Text(
                        "Every grid has a positive odd count of missed contexts. Each missed "
                        + "context contributes to four grid counts, so at least three must "
                        + "be missed. At weight three, the twelve incidences give one grid "
                        + "with three misses and nine with one. Two intersecting matchings "
                        + "would force two grids to contain all three misses. Thus the three "
                        + "missed matchings form a ruling. Conversely each pair in a ruling "
                        + "shares only its ruling's grid. The remaining nine incidences go "
                        + "one apiece to the other nine grids. Every ruling is therefore "
                        + "grid-odd and is attained. Its grid is uniquely determined, so "
                        + "the twenty distinct rulings give 640 labeled optimal valuations.")),
                    Paragraph(Text(
                        "In the standard two-qubit model, label the five edges incident with "
                        + "vertex 5 by XI, YI, ZX, ZY and ZZ in vertex order. The other edge "
                        + "labels are sums of their endpoints' binary labels. Distinct labels "
                        + "pair to zero exactly for disjoint edges. The perfect matchings "
                        + "identify exactly the nonzero isotropic triples. The canonical Pauli "
                        + "triple-product identity gives three negative contexts in this "
                        + "labeling. Their sign vector has odd parity in each grid. A change "
                        + "of representative signs by t co-switches the valuation to x + t "
                        + "and the context signs to s + At, preserving every mismatch.")),
                    Paragraph(Text(
                        "Muller et al., §2.3 Proposition 1, gives contextuality degree three. "
                        + "Li, Gupta and Ganesh, §4 Lemmas 6–8 and Proposition 10, give the "
                        + "Pauli grid identity, the incidences and the necessary ruling shape "
                        + "for doilies of quadrics. Their §6 Theorem 15 counts optimizers of "
                        + "the four-qubit hyperbolic quadric. The theorem here classifies "
                        + "all attainable patterns and their fibers in one labeled doily. "
                        + "The checked matrix identification uses the standard two-qubit "
                        + "model. The binary classification applies to any sign vector "
                        + "satisfying the ten odd grid checks."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Quantum/Contextuality/LinearDoilyNegativeLineParity"))]));
}
