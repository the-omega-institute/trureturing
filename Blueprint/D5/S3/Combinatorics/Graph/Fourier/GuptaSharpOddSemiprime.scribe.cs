using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Fourier;

internal sealed class GuptaSharpOddSemiprimeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Fourier/GuptaSharpOddSemiprime";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/guptaferguson2026additiveenergy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp cyclic labelings at distinct odd semiprime orders",
        H("Sharp cyclic labelings at distinct odd semiprime orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-iff-twisted-difference"),
                DeclarationHandle.Create(Module + ".sharp_iff_twisted_difference"),
                H("Classification by twisted differences"),
                StatementSource.FromAuthor(Disp(ResultStatement())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Gupta et al., Additive energy and Fourier complexity of graphs, arXiv:2610.31807v1, Question 12.1 asks for a structural replacement for the Boolean constraints of Section 4, including the clause ‘at orders with several distinct prime divisors’. This equivalence covers every order pq for distinct odd primes p and q, every vertex type V, every simple graph G with an edge and every fixed bijection from ZMod (pq) to V. Sharp is Definition 3.12 applied to the pullback of G along that bijection. Disconnected graphs, singular adjacency matrices and zero Fourier columns are allowed.")),
                    Paragraph(Text("Theorem 3.15 and the Fourier normal form of Theorem 4.1 reduce sharpness to column sparsity of the Hermitian Fourier adjacency B = F A F*, where A is the rational zero-one matrix in the fixed labels and F has negative character exponent. The two square-root normalizations combine to 1/N, giving B(i,j) as the sum over x,y of A(x,y) times the character at jy−ix, divided by N. Negating the column frequency recovers the paper's F A F. An edge and nonnegative entries give a nonzero coefficient at (0,0). The support involution is unit-equivariant as in Proposition 4.5 and extends by the identity to empty columns.")),
                    Paragraph(Text("Under the Chinese remainder isomorphism there are four unit orbits, according to which coordinates are nonzero. Each active orbit carries one sign on each nonzero coordinate, because the involution is equivariant and squares to the identity. On the zero diagonal x = y, grouping the inverse Fourier expansion by the frequency difference τ(j)−j makes each fiber sum vanish. Negatively signed coordinates multiply by −2 in that difference. If the mixed orbit has signs (−,−), its mixed diagonal frequencies have singleton active fibers, which excludes that case. With mixed signs (+,−), a negative first-axis sign also has singleton active fibers. The other asymmetric case follows by swapping the primes. With no active mixed orbit or with signs (+,+), the diagonal excludes negative signs on either active axis.")),
                    Paragraph(Text("For mixed signs (+,−) the remaining support is compatible with (1,−1), except for possible positive second-axis frequencies. Its normalized inverse transform, after taking real parts, has the form F(d,s)+H(t). Here d is the first-coordinate difference, while s and t are the second-coordinate sum and difference. For fixed d every pair (s,t) occurs because 2 is invertible. Two nonconstant functions of independent variables would give at least three distinct sums, by choosing two ordered values of each function. The adjacency takes only 0 and 1. If any F(d,·) varies, H is constant and the matrix depends only on the twisted difference for (1,−1). If all such slices of F are constant, it depends only on the ordinary difference. Swapping the prime coordinates handles the other mixed sign.")),
                    Paragraph(Text("Take S to be the first-row support, the labels z adjacent to label 0. The edge hypothesis makes it nonempty. Symmetry gives S = −aS, and irreflexivity excludes every diagonal difference (1−a)x from S. Conversely the displayed adjacency criterion gives A(x,y) = A(0,y−ax). Substituting t = y−ax in the Fourier sum leaves a factor that sums the character at (aj−i)x over x. Orthogonality kills that factor when i ≠ aj. Therefore each column has at most one nonzero entry and Theorem 3.15 gives sharpness. This proves sufficiency in the form of Proposition 4.7 and necessity throughout the distinct odd semiprime branch."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("gupta-ferguson-2026-sharp-distinct-odd-semiprime-labelings"),
                    ResolutionKind.Proved)))));

    private static Formula ResultStatement()
    {
        Formula v = F.Id("V");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula g = F.Id("G");
        Formula label = F.Id("label");
        Formula a = F.Id("a");
        Formula s = F.Id("S");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula z = F.Id("z");
        Formula n = new Formula.Binary(p, FormulaBinaryOperator.Multiply, q);
        Formula cyclic = Call("ZMod", Par(n));
        Formula asResidue = Call("val", a);
        Formula edge = Exists("x", v, Exists("y", v, Call("Adj", g, x, y)));
        Formula sharp = Call("Sharp", Call("comap", g, label));
        Formula symmetry = Eq(Call("image", Lambda("z", cyclic,
            new Formula.Binary(Seq(Minus, asResidue), FormulaBinaryOperator.Multiply, z)), s), s);
        Formula diagonal = Call("Disjoint", s, Call("range", Lambda("x", cyclic,
            new Formula.Binary(Par(new Formula.Binary(D(1), FormulaBinaryOperator.Subtract, asResidue)),
                FormulaBinaryOperator.Multiply, x))));
        Formula difference = new Formula.Binary(y, FormulaBinaryOperator.Subtract,
            new Formula.Binary(asResidue, FormulaBinaryOperator.Multiply, x));
        Formula adjacency = All("x", cyclic, All("y", cyclic,
            Logic(Call("Adj", g, Call("label", x), Call("label", y)), FormulaLogicOperator.Iff,
                Call("Mem", difference, s))));
        Formula criterion = Exists("a", Call("Units", cyclic), Exists("S", Call("Set", cyclic),
            And(Eq(new Formula.Power(a, D(2)), D(1)),
                And(Call("Nonempty", s), And(symmetry, And(diagonal, Par(adjacency)))))));
        Formula scope = And(Call("Prime", p), And(Call("Prime", q), And(Call("Odd", p),
            And(Call("Odd", q), new Formula.Relation(p, FormulaRelationOperator.NotEqual, q)))));
        return All("V", Call("Type", F.Id("u")), All("p", F.Id("Nat"), All("q", F.Id("Nat"),
            Logic(Par(scope), FormulaLogicOperator.Implies,
                Seq(Left, Open,
                    All("G", Call("SimpleGraph", v), All("label", Call("Equiv", cyclic, v),
                        Logic(Par(edge), FormulaLogicOperator.Implies,
                            Par(Logic(sharp, FormulaLogicOperator.Iff, Par(criterion)))))),
                    Right, Close)))));
    }

    private static Formula Bind(Formula quantifier, string name, Formula type, Formula body) =>
        Seq(quantifier, Sp, F.Id(name), Sp, InMacro, Sp, type, Comma, Sp, body);

    private static Formula All(string name, Formula type, Formula body) =>
        Bind(Forall, name, type, body);

    private static Formula Exists(string name, Formula type, Formula body) =>
        Bind(F.Exists, name, type, body);

    private static Formula Lambda(string name, Formula type, Formula body) =>
        Par(Seq(F.Id("fun"), Sp, Par(Seq(F.Id(name), Colon, type)), Sp, Mapsto, Sp, body));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        Logic(left, FormulaLogicOperator.And, right);

    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);

    private static Formula Par(Formula formula) => Seq(Open, formula, Close);
}
