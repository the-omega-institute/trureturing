using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.LiFullCharacter;

internal sealed class FullSpectrumBoundDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.fullSpectrumBound";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/FiniteGeometry/li2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full codimension-r character spectrum requires n − r + 1 < 2^(k − r + 1).",
        H("The necessary bound for a full projective character spectrum"),
        Blocks(Describe.Lean(
            DescribeId.Create("li-full-character-spectrum-bound"), DeclarationHandle.Create(Gid),
            H("Necessity in Li–Li–Luo Problem 5.1"), StatementSource.FromAuthor(Disp(BoundBody())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(DefinitionDsl.Text("Shitao Li, Yang Li and Gaojun Luo ask in arXiv:2610.42006v1, §5, Problem 5.1, whether an r-full projective system can exist at or above this threshold in the range 2 ≤ r ≤ k − 2, including outside the common-flat configuration of Proposition 3.3.")),
                Paragraph(DefinitionDsl.Text("Over the finite field of order q, a nonzero vector at each index represents one occurrence in a projective multiset of size n. Spanning over the field gives rank k. A codimension-r flat comes from a vector subspace of rank k − r, and its character is the sum of the multiplicities on the flat. Realizing the masses 0 through n − r is equivalent to realizing the complementary characters r through n.")),
                Paragraph(DefinitionDsl.Text("The theorem applies over any field, with r a natural number at most the ambient dimension. Each required mass may be realized by a different subspace. Proposition 3.3 of the paper requires all realizing flats to be hyperplanes of one projective (k − r)-flat containing all but r − 1 occurrences. The bound here follows from fullness alone for the spanning family of nonzero representatives.")),
                Paragraph(DefinitionDsl.Text("Start at a rank-(k − r) subspace of mass n − r. The r occurrences outside it can increase rank by at most r, so its own occurrences span it. For each supported subspace of positive rank encountered in the descent, fullness supplies a comparison subspace of mass one less. The rank descent theorem bounds the next deficit by twice the current deficit plus two. The initial deficit is zero, and the zero subspace has no occurrences, so n − r is at most 2^(k − r + 1) − 2.")),
                Paragraph(DefinitionDsl.Text("Li, Li and Luo establish sufficiency in Theorem 1.2(i). For 1 ≤ r ≤ k ≤ n over a finite field they construct a full system whenever the strict inequality holds. Their construction and the necessity above give the criterion in Conjecture 1."))),
            DescribeRole.Theorem))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Parens(Formula value) => Seq(Left, Open, value, Right, Close);
    private static Formula Instance(string name, params Formula[] args) => Seq(OpenBracket, App(name, args), CloseBracket);
    private static Formula Typed(Formula value, Formula type) => Seq(value, Sp, Colon, Sp, type);
    private static Formula Bind(Formula quantifier, Formula value, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parens(Typed(value, type)), Comma, Sp, body);
    private static Formula Rel(Formula left, Formula relation, Formula right) => Seq(left, Sp, relation, Sp, right);

    private static Formula BoundBody()
    {
        Formula k = FormulaDsl.Id("K");
        Formula e = FormulaDsl.Id("E");
        Formula indices = FormulaDsl.Id("I");
        Formula v = FormulaDsl.Id("v");
        Formula i = FormulaDsl.Id("i");
        Formula r = FormulaDsl.Id("r");
        Formula m = FormulaDsl.Id("m");
        Formula w = FormulaDsl.Id("W");
        Formula nat = Seq(Mathbb, Grp(FormulaDsl.Id("N")));
        Formula rank = App("finrank", k, e);
        Formula card = new Formula.Apply(Seq(Named("Fintype"), Dot, Named("card")), [indices]);
        Formula remainingMass = Rel(card, Minus, r);
        Formula remainingRank = Rel(rank, Minus, r);
        Formula nonzero = Bind(Forall, i, indices, Rel(new Formula.Apply(v, [i]), Neq, D(0)));
        Formula spans = Rel(App("span", k, App("range", v)), Eq, Named("top"));
        Formula full = Bind(Forall, m, nat, Rel(Rel(m, Le, remainingMass), Rightarrow,
            Bind(Exists, w, App("Submodule", k, e), Rel(
                Rel(App("finrank", k, w), Eq, remainingRank), Land, Rel(App("mass", v, w), Eq, m)))));
        Formula bound = Rel(Rel(remainingMass, Plus, D(1)), Lt,
            new Formula.Power(D(2), Rel(remainingRank, Plus, D(1))));
        return Seq(Forall, Sp, Parens(Typed(Seq(k, Sp, e, Sp, indices), Named("Type"))), Comma, Sp,
            Instance("Field", k), Sp, Instance("AddCommGroup", e), Sp, Instance("Module", k, e), Sp,
            Instance("Fintype", indices), Sp, Instance("FiniteDimensional", k, e), Sp,
            Bind(Forall, v, new Formula.TypeArrow(indices, e), Seq(Parens(nonzero), Sp, Rightarrow, Sp,
                spans, Sp, Rightarrow, Sp, Bind(Forall, r, nat, Seq(
                    Rel(r, Le, rank), Sp, Rightarrow, Sp, Parens(full), Sp, Rightarrow, Sp, bound)))));
    }
}
