using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class SubspaceOrthocomplementsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/SubspaceOrthocomplements.";

    private static readonly Formula K = F.Id("K"), V = F.Id("V"), U = F.Id("U"),
        Nat = Seq(Mathbb, Grp(F.Id("N"))), Sub = Call("Sub", F.Id("K"), F.Id("V"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over a finite division ring, the lattice of subspaces has an orthocomplement exactly in dimension at most one, and in dimension two when the number of scalars is odd.",
        H("Orthocomplements of finite subspace lattices"),
        Blocks(
            Paragraph(Text("Throughout, K is a division ring with finitely many elements and V is a left vector space over K. Sub(K,V) is the set of subspaces of V ordered by inclusion, dim is the dimension as a cardinal, and finrank is the dimension as a natural number. A one-dimensional subspace U is called self-orthogonal for a map perp of Sub(K,V) to itself when U is contained in perp(U).")),
            Describe.Lean(DescribeId.Create("subspace-self-orthogonal-count"),
                DeclarationHandle.Create(Prefix + "self_orthogonal_count"),
                H("Self-orthogonal lines in dimension three"),
                StatementSource.FromAuthor(Disp(Count())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The one-dimensional and two-dimensional subspaces of a three-dimensional space are the points and lines of a projective plane, whose order is the number of elements of K because a two-dimensional space has |K|+1 one-dimensional subspaces. An order-reversing involution exchanges the least and the greatest subspace and carries atoms to coatoms, so it sends one-dimensional subspaces to two-dimensional ones. If p is contained in perp(q) then q is contained in perp(p). The count of absolute points of a polarity applies."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subspace-self-orthogonal-exists"),
                DeclarationHandle.Create(Prefix + "exists_self_orthogonal"),
                H("A self-orthogonal line in every dimension above two"),
                StatementSource.FromAuthor(Disp(Exist())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Suppose there is no self-orthogonal line. A nonzero vector in the intersection of U and perp(U) would span one, so this intersection is zero for every U. Choose a three-dimensional subspace W and send a subspace U of W to the intersection of perp(U) with W. This reverses order. Applying it twice gives the intersection of U + perp(W) with W, which by the modular law is U + (perp(W) intersected with W) = U. The three-dimensional case then supplies a self-orthogonal line inside W, a contradiction.")),
                    Paragraph(Text("Two hypotheses are shown to be needed by examples checked in the Lean source. Over the real numbers the Euclidean orthocomplement of a three-dimensional space has no self-orthogonal line. Sending the zero subspace to V and every other subspace to zero satisfies U <= perp(W) if and only if W <= perp(U), and has no self-orthogonal line, so being an involution cannot be weakened to this symmetry. The bound on the dimension is sharp by the next theorem."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("subspace-orthocomplement-iff"),
                DeclarationHandle.Create(Prefix + "exists_orthocomplement_iff"),
                H("When an orthocomplement exists"),
                StatementSource.FromAuthor(Disp(Classify())), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Here IsCompl(U,W) says that U and W intersect in zero and together span V. In dimension above two a self-orthogonal line U would lie in the intersection of U and perp(U), which is zero. In dimension two an orthocomplement restricts to an involution without fixed points on the |K|+1 one-dimensional subspaces, so |K|+1 is even.")),
                    Paragraph(Text("Conversely, in dimension at most two any two distinct proper nonzero subspaces are complementary lines. If their number is even, pair them off and exchange each pair, and exchange zero with V. In dimension at most one there are none, and in dimension two there are |K|+1. In particular, in characteristic two no space of dimension at least two has an orthocomplement."))),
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

    private static Formula Count()
    {
        Formula s = F.Id("s"), k = F.Id("k"), square = Seq(s, Caret, D(2)), size = Call("card", K);
        Formula count = Call("card", Seq(OpenBrace, U, Colon, Sub, Mid, Sp,
            Call("finrank", K, U), Eq, D(1), Sp, Land, Sp, U, Leq, Sp, Perp(U), CloseBrace));
        return Aligned(Spaces(),
            Amp, Call("finrank", K, V), Eq, D(3), Implies, Sp, Forall, Sp, Map(), Comma, Sp,
            Reversing(), Implies, RowBreak,
            Amp, Open, Neg, Sp, Call("IsSquare", size), Implies, Sp, count, Eq, size, Plus, D(1), Close, Sp, Land, RowBreak,
            Amp, Forall, Sp, s, Colon, Nat, Comma, Sp, size, Eq, square, Implies, Sp, Exists, Sp, k, Colon, Nat, Comma, RowBreak,
            Amp, Quad, Sp, count, Eq, square, Plus, D(1), Plus, D(2), k, s, Sp, Land, Sp,
            D(2), k, Plus, s, Leq, Sp, square);
    }

    private static Formula Exist() => Aligned(Spaces(),
        Amp, D(2), Lt, Call("dim", K, V), Implies, Sp, Forall, Sp, Map(), Comma, Sp,
        Reversing(), Implies, RowBreak,
        Amp, Exists, Sp, U, Colon, Sub, Comma, Sp, Call("finrank", K, U), Eq, D(1), Sp, Land, Sp,
        U, Leq, Sp, Perp(U));

    private static Formula Classify() => Aligned(Spaces(),
        Amp, Open, Exists, Sp, Map(), Comma, Sp, Reversing(), Sp, Land, Sp,
        Forall, Sp, U, Colon, Sub, Comma, Sp, Call("IsCompl", U, Perp(U)), Close, RowBreak,
        Amp, Iff, Sp, Call("dim", K, V), Leq, Sp, D(1), Sp, Lor, Sp,
        Open, Call("dim", K, V), Eq, D(2), Sp, Land, Sp, Call("Odd", Call("card", K)), Close);
}
