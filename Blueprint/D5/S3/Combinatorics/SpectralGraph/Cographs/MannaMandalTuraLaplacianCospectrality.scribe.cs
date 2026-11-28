using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.Cographs;

internal sealed class MannaMandalTuraLaplacianCospectralityDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraLaplacianCospectrality.";
    private static readonly LibraryNoteRef CospectralityQuestion =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026cographcospectrality");
    private static readonly LibraryNoteRef DistanceLaplacianTransfer =
        LibraryNoteRef.Create("D5/L/QuadraticForms/mannamandaltura2026distancelaplacian");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The proportion of unlabeled cographs with a Laplacian-cospectral cograph mate tends to one.",
        H("Laplacian-cospectral mates of unlabeled cographs"),
        Blocks(
            Paragraph(Text("Manna, Mandal and Tura, arXiv:2611.06981v1, printed p. 23, "
                + "Open Problem 14.7, first sentence, asks “Do almost all cographs have a Laplacian-cospectral "
                + "(equivalently, by Corollary 9.2(c), distance Laplacian-cospectral) mate?” "
                + "A cograph is a finite simple graph with no induced path on four vertices. "
                + "At each order the measure is uniform on graph isomorphism classes. "
                + "A mate lies in the indicated population and is nonisomorphic to the original graph.")),
            Describe.Lean(
                DescribeId.Create("cograph-distance-laplacian-transfer"),
                DeclarationHandle.Create(Owner + "distanceLaplacian_charpoly_eq_iff"),
                H("Ordinary and distance Laplacian cospectrality at fixed connected order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(DistanceLaplacianTransfer),
                Blocks(Paragraph(Text("For any two connected cographs on n vertices, equality of the "
                    + "distance-Laplacian characteristic polynomials over the integers is equivalent "
                    + "to equality of the ordinary Laplacian characteristic polynomials over the integers. "
                    + "Here the distance Laplacian is the diagonal of the row sums of the native "
                    + "shortest-path matrix minus that matrix. The connected cograph distance formula gives "
                    + "DL = 2nI − 2J − L. Both Laplacians vanish on the constant line. "
                    + "On the quotient by that line their operators differ by the reflection x ↦ 2n − x. "
                    + "The determinant identity removes one copy of the constant-line factor and "
                    + "preserves all other multiplicities. The survey gives the spectrum formula "
                    + "in Theorem 9.1 on printed p. 17 and the fixed-order equivalence in Corollary "
                    + "9.2(c) on printed p. 18."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cograph-laplacian-cospectrality-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("Vanishing singleton proportions"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(CospectralityQuestion),
                Blocks(
                    Paragraph(Text("C(n) is the set of all isomorphism classes at order n and K(n) is its "
                        + "connected subset. B(n) and S(n) are the singleton fibers of the integer "
                        + "ordinary Laplacian characteristic polynomial of the degree matrix minus "
                        + "the adjacency matrix in C(n) and K(n), respectively. "
                        + "T(n) is the singleton fiber population for the integer distance Laplacian "
                        + "in K(n). Cardinalities in the inequalities are cast to the reals. Both "
                        + "members of a connected comparison are connected.")),
                    Paragraph(Text("The disjoint union of a triangle with a three-leaf star and the "
                        + "disjoint union of a three-vertex path with a paw are nonisomorphic disconnected "
                        + "cographs with the same Laplacian characteristic polynomial. More generally, "
                        + "for a at least three, take the clique of order a and the star of order a + 1. "
                        + "On the other side take the star of order a and the graph obtained by adjoining "
                        + "a universal vertex to a clique of order a − 1 and one isolated vertex. "
                        + "Adding a universal vertex shifts the factors off the constant line by one "
                        + "and adds a root at the new graph order. The products of the two component "
                        + "polynomials agree on both sides. At any rooted occurrence "
                        + "of the first unsigned seven-leaf hierarchy, replace it by the second with the "
                        + "same root operation. Disjoint sum preserves the polynomial by the block "
                        + "determinant product. Complementation reflects the spectrum on the quotient "
                        + "by constants, so join preserves equality as well. At each ancestor, "
                        + "an isomorphism would match the multiset of child isomorphism classes. "
                        + "Cancelling the unchanged children would force the replaced child and "
                        + "its replacement to be isomorphic. This propagates nonisomorphism to the root.")),
                    Paragraph(Text("Each unordered hierarchy with n leaves and no unary vertices gives "
                        + "one connected class and one disconnected class for n at least two. If H(n) "
                        + "counts these hierarchies and A(n) counts those avoiding the fixed pattern, "
                        + "both ordinary Laplacian singleton proportions are bounded by A(n)/H(n). "
                        + "The root multiset series and the strict avoidance-radius argument follow "
                        + "Wang and Huang, Almost all cographs have a cospectral mate, "
                        + "arXiv:2507.16730v1, Section 3, especially Theorem 10. "
                        + "A binary-root product bound gives H(n) at least C/s^n for positive C and a "
                        + "point s between the two radii. Summability of A(n)s^n gives A(n)/H(n) tending "
                        + "to zero. Fixed-order polynomial transfer gives exactly the same singleton "
                        + "count for the connected distance Laplacian as for the connected ordinary "
                        + "Laplacian. This bounds the density of cographs determined by their ordinary "
                        + "Laplacian within the cograph population. The second sentence of Open Problem "
                        + "14.7 asks which individual cographs are determined by their L-, Q-, D- or "
                        + "S-spectrum, a classification outside the scope of these bounds."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("manna-mandal-tura-2026-cograph-laplacian-cospectrality"),
                    ResolutionKind.Proved)))));

    private static Formula Nat() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Real() => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Call(string name, Formula value) => new Formula.Apply(F.Id(name), [value]);
    private static Formula Count(string name) =>
        Seq(Lvert, Sp, Call(name, F.Id("n")), Sp, Rvert);

    private static Formula Bound(string exceptional, string population) =>
        Seq(Count(exceptional), Sp, Lt, Sp, Varepsilon, Sp, Cdot, Sp, Count(population));

    private static Formula ResultFormula() =>
        Seq(Forall, Sp, Varepsilon, Sp, Colon, Sp, Real(), Comma, Sp,
            D(0), Sp, Lt, Sp, Varepsilon, Sp, Rightarrow, Sp,
            Exists, Sp, F.Id("N"), Sp, Colon, Sp, Nat(), Comma, Sp,
            D(2), Sp, Leq, Sp, F.Id("N"), Sp, Land, Sp,
            Open, Forall, Sp, F.Id("n"), Sp, Colon, Sp, Nat(), Comma, Sp,
            F.Id("N"), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp,
            Open, Bound("B", "C"), Sp, Land, Sp, Bound("S", "K"), Sp, Land, Sp,
            Bound("T", "K"), Close, Close);
}
