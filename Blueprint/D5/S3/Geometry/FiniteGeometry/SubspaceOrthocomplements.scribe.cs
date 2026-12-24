using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class SubspaceOrthocomplementsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.";

    private static readonly LibraryNoteRef
        DevillersParkinsonVanMaldeghem =
            LibraryNoteRef.Create("D5/L/LieTheory/devillersparkinsonvanmaldeghem2012automorphisms"),
        HerrmannRoddy = LibraryNoteRef.Create("D5/L/Algebra/herrmannroddy2015proatomic");

    private static readonly Formula K = F.Id("K"), V = F.Id("V"), U = F.Id("U"),
        Sub = Call("Sub", F.Id("K"), F.Id("V"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a finite division ring, the lattice of subspaces has an orthocomplement exactly in dimension at most one, and in dimension two when the number of scalars is odd.",
        H("Orthocomplements of finite subspace lattices"),
        Blocks(
            Paragraph(Text("Throughout, K is a division ring with finitely many elements and V is a left vector space over K. Sub(K,V) is the set of subspaces of V ordered by inclusion, dim is the dimension as a cardinal, and finrank is the dimension as a natural number. A one-dimensional subspace U is called self-orthogonal for a map perp of Sub(K,V) to itself when U is contained in perp(U). A finite division ring is a field by Wedderburn's theorem, so the statements only spare the commutativity hypothesis.")),
            Describe.Lean(DescribeId.Create("subspace-self-orthogonal-exists"),
                DeclarationHandle.Create(Prefix + "exists_self_orthogonal"),
                H("A self-orthogonal line in every dimension above two"),
                StatementSource.FromAuthor(Disp(Exist())),
                AssessedProvenance.FromLiterature(DevillersParkinsonVanMaldeghem),
                Blocks(
                    Paragraph(Text("The hypotheses say that perp is an anti-automorphism of the lattice Sub(K,V) and inv is its inverse. Neither involutivity nor a complement law is assumed. In finite dimension the lattice is finite, and every injective order-reversing map is such an anti-automorphism. In infinite dimension the lattice has no anti-automorphism, so the statement is vacuous there. This remark is not stated in Lean. An anti-automorphism would turn the distributivity of intersection over increasing unions into a+inf b_n = inf(a+b_n) for decreasing b_n. That fails for independent vectors e_0, e_1, ... with b_n the span of e_n, e_(n+1), ... and a the span of all e_i-e_(i+1): the left side is a, and the right side contains e_0, which is not in a.")),
                    Paragraph(Text("Suppose there is no self-orthogonal line for perp. Since A is contained in perp(B) exactly when B is contained in inv(A), there is none for inv either. Choose a three-dimensional subspace W. Its one-dimensional and two-dimensional subspaces are the points and lines of a projective plane. For a line U of W, perp(U) is a coatom that does not contain U, so it meets W in a plane. The same holds for inv(U). The two maps from points to lines are adjoint for incidence, so the congruence for absolute points of a correlation applies. The number of absolute points would be zero, and the order of the plane would divide 1, which is impossible.")),
                    Paragraph(Text("In dimension three this is the existence of absolute points of a correlation of a finite projective plane, result 1 of section 3.3 of Dembowski. In finite dimension at least four it is a case of a theorem of Devillers, Parkinson and Van Maldeghem (arXiv:1203.6172v1, Theorem 1.2, stated in the abstract also for finite irreducible spherical buildings of rank at least three). An anti-automorphism is an automorphism of the building of V, and a line U is opposite to perp(U) exactly when U is not contained in perp(U), so without self-orthogonal lines every residue of one type would go to an opposite one. The proof given here does not use buildings and reduces directly to a three-dimensional subspace.")),
                    Paragraph(Text("Examples checked in the Lean source show the role of the hypotheses. Finiteness of K: over the real numbers the Euclidean orthocomplement of a three-dimensional space has no self-orthogonal line. Reversal of order: in every three-dimensional space over a finite K, pairing each line with a plane that does not contain it, and zero with V, gives an involution that sends every subspace to a complement and has no self-orthogonal line. Invertibility: sending zero to V and every other subspace to zero reverses order and satisfies U <= perp(W) if and only if W <= perp(U), but has no self-orthogonal line.")),
                    Paragraph(Text("The bound on the dimension cannot be lowered: in dimension two an anti-automorphism that sends every subspace to a complement exists for every finite K, and this is also checked in the Lean source. If perp is moreover an involution, the bound is sharp only when |K| is odd. For even |K| an involution of the odd number |K|+1 of lines has a fixed line, so the conclusion already holds in dimension two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subspace-orthocomplement-iff"),
                DeclarationHandle.Create(Prefix + "exists_orthocomplement_iff"),
                H("When an orthocomplement exists"),
                StatementSource.FromAuthor(Disp(Classify())), AssessedProvenance.FromLiterature(HerrmannRoddy),
                Blocks(
                    Paragraph(Text("Here IsCompl(U,W) says that U and W intersect in zero and together span V. In dimension above two a self-orthogonal line U would lie in the intersection of U and perp(U), which is zero. In dimension two an orthocomplement restricts to an involution without fixed points on the |K|+1 one-dimensional subspaces, so |K|+1 is even.")),
                    Paragraph(Text("Conversely, in dimension at most two any two distinct proper nonzero subspaces are complementary lines. If their number is even, pair them off and exchange each pair, and exchange zero with V. In dimension at most one there are none, and in dimension two there are |K|+1. In particular, in characteristic two no space of dimension at least two has an orthocomplement.")),
                    Paragraph(Text("Involutivity is used only for the parity of |K|+1. For an anti-automorphism that sends every subspace to a complement, the previous theorem still bounds the dimension by two, but then every finite K is allowed. Reversal of order cannot be dropped, by the example in dimension three described above.")),
                    Paragraph(Text("In finite dimension the result follows from the known description of finite modular ortholattices, which Herrmann and Roddy state as Theorem 2.10 and credit to Baer and to Birkhoff and von Neumann. The proof given here does not use that description and also covers infinite dimension."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Perp(Formula x) => Call("perp", x);

    private static Formula Spaces() => Seq(
        Amp, Forall, Sp, Open, K, Sp, V, Colon, F.Id("Type"), Close, Sp,
        OpenBracket, Call("DivisionRing", K), CloseBracket, Sp,
        OpenBracket, Call("Finite", K), CloseBracket, Sp,
        OpenBracket, Call("AddCommGroup", V), CloseBracket, Sp,
        OpenBracket, Call("Module", K, V), CloseBracket, Comma, RowBreak);

    private static Formula Map() => Seq(F.Id("perp"), Colon, Sub, To, Sp, Sub);

    private static Formula Reversing() => Seq(
        Call("Antitone", F.Id("perp")), Sp, Land, Sp, Call("Involutive", F.Id("perp")));

    private static Formula Aligned(params Formula[] items) => Seq(
        Begin, Grp(F.Id("aligned")), Seq(items), End, Grp(F.Id("aligned")));

    private static Formula Exist()
    {
        Formula perp = F.Id("perp"), inv = F.Id("inv");
        return Aligned(Spaces(),
            Amp, D(2), Lt, Call("dim", K, V), Implies, Sp,
            Forall, Sp, perp, Sp, inv, Colon, Sub, To, Sp, Sub, Comma, RowBreak,
            Amp, Call("Antitone", perp), Sp, Land, Sp, Call("Antitone", inv), Sp, Land, Sp,
            Call("LeftInverse", inv, perp), Sp, Land, Sp, Call("RightInverse", inv, perp), Implies, RowBreak,
            Amp, Exists, Sp, U, Colon, Sub, Comma, Sp, Call("finrank", K, U), Eq, D(1), Sp, Land, Sp,
            U, Leq, Sp, Perp(U));
    }

    private static Formula Classify() => Aligned(Spaces(),
        Amp, Open, Exists, Sp, Map(), Comma, Sp, Reversing(), Sp, Land, Sp,
        Forall, Sp, U, Colon, Sub, Comma, Sp, Call("IsCompl", U, Perp(U)), Close, RowBreak,
        Amp, Iff, Sp, Call("dim", K, V), Leq, Sp, D(1), Sp, Lor, Sp,
        Open, Call("dim", K, V), Eq, D(2), Sp, Land, Sp, Call("Odd", Call("card", K)), Close);
}
