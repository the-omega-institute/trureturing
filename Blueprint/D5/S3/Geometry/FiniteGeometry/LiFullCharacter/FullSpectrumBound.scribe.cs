using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.LiFullCharacter;

internal sealed class FullSpectrumBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/LiFullCharacter/FullSpectrumBound.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/FiniteGeometry/li2026extremal");
    private static readonly Formula K = FormulaDsl.Id("K");
    private static readonly Formula E = FormulaDsl.Id("E");
    private static readonly Formula I = FormulaDsl.Id("I");
    private static readonly Formula Vectors = FormulaDsl.Id("v");
    private static readonly Formula Subspace = App("Submodule", K, E);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A full codimension-r character spectrum requires n − r + 1 < 2^(k − r + 1).",
        H("The necessary bound for a full projective character spectrum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("li-full-character-spectrum-bound"), DeclarationHandle.Create(Prefix + "full_spectrum_bound"),
                H("Necessity in Li–Li–Luo Problem 5.1"), StatementSource.FromAuthor(Disp(BoundBody())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text("Problem 5.1 asks whether an r-full projective system can exist at or above this threshold in the range 2 ≤ r ≤ k − 2, including outside the common-flat configuration of Proposition 3.3.")),
                    Paragraph(DefinitionDsl.Text("Over the finite field of order q, a nonzero vector at each index represents one occurrence in a projective multiset of size n. Spanning over the field gives rank k. A codimension-r flat comes from a vector subspace of rank k − r, and its character is the sum of the multiplicities on the flat. Realizing the masses 0 through n − r is equivalent to realizing the complementary characters r through n.")),
                    Paragraph(DefinitionDsl.Text("The theorem applies over any field, with r a natural number at most the ambient rank. The finite spanning family gives the ambient space finite dimension. The mass-zero case of fullness forces every vector to be nonzero, since a zero vector would contribute to every subspace. Each required mass may be realized by a different subspace. Proposition 3.3 of the paper treats the case where all realizing flats are hyperplanes of one projective (k − r)-flat containing all but r − 1 occurrences.")),
                    Paragraph(DefinitionDsl.Text("Start at a rank-(k − r) subspace of mass n − r. The r occurrences outside it can increase rank by at most r, so its own occurrences span it. For each supported subspace of positive rank encountered in the descent, fullness supplies a comparison subspace of mass one less. The step below bounds the next deficit by twice the current deficit plus two. The initial deficit is zero, and the zero subspace has no occurrences, so n − r is at most 2^(k − r + 1) − 2.")),
                    Paragraph(DefinitionDsl.Text("Li, Li and Luo establish sufficiency in Theorem 1.2(i). For 1 ≤ r ≤ k ≤ n over a finite field, they start with an ordinary full-spectrum system of rank k − r + 1 and size n − r + 1 from Theorem 2.2. Proposition 3.2 adds r − 1 independent occurrences in a complementary summand. Their construction and the necessity above give the criterion in Conjecture 1."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("li-li-luo-full-projective-character-spectrum"),
                    ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("li-full-character-mass"), DeclarationHandle.Create(Prefix + "mass"),
                H("Mass of a subspace"), StatementSource.FromAuthor(Disp(MassBody())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("Each index contributes one to the mass if its vector belongs to the subspace. Separate indices count separately even when their vectors are equal or represent the same projective point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("li-full-character-supported"), DeclarationHandle.Create(Prefix + "Supported"),
                H("Supported subspace"), StatementSource.FromAuthor(Disp(SupportedBody())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("A subspace is supported when the vectors at the indices it contains generate the entire subspace. This predicate is defined for arbitrary index types and arbitrary ambient dimension."))),
                DescribeRole.Definition),
            new DocumentBlock.Section(
                H("One step of rank descent"),
                Blocks(
                    Paragraph(DefinitionDsl.Text("The finite family spans the ambient space and may contain zero vectors. The subspace V is supported and has positive rank. The comparison subspace F has mass exactly one less than V, so their intersection has smaller rank than V. Both mass bounds use the size of the index type minus the codimension of F. All displayed subtractions are in the natural numbers.")),
                    new DocumentBlock.DisplayFormula(Disp(DescentBody())),
                    Paragraph(DefinitionDsl.Text("Positive rank is needed for the step. With an empty family in the zero space and V = F = 0, the comparison mass equality holds by truncated subtraction and no subspace has rank one less than V.")),
                    Paragraph(DefinitionDsl.Text("The occurrences outside the sum of V and F span the quotient by that sum. The dimension identity for the sum and intersection, together with inclusion-exclusion on the occurrence indices, gives a lower bound on the mass of the intersection. The span of the occurrences in the intersection has the same mass. Extend this span inside V by independent occurrences until it has rank one less than V. Each added occurrence increases the mass by at least one.")))))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(FormulaDsl.Id(name)));
    private static Formula App(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Parens(Formula value) => Seq(Left, Open, value, Right, Close);
    private static Formula Instance(string name, params Formula[] args) => Seq(OpenBracket, App(name, args), CloseBracket);
    private static Formula Typed(Formula value, Formula type) => Seq(value, Sp, Colon, Sp, type);
    private static Formula Bind(Formula quantifier, Formula value, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parens(Typed(value, type)), Comma, Sp, body);
    private static Formula Rel(Formula left, Formula relation, Formula right) => Seq(left, Sp, relation, Sp, right);

    private static Formula OverFamily(Formula body, params Formula[] instances) =>
        Seq(Forall, Sp, Parens(Typed(Seq(K, Sp, E, Sp, I), Named("Type"))), Comma, Sp,
            Instance("Field", K), Sp, Instance("AddCommGroup", E), Sp, Instance("Module", K, E), Sp,
            Seq(instances), Bind(Forall, Vectors, new Formula.TypeArrow(I, E), body));

    private static Formula Mass(Formula subspace) => App("mass", Vectors, subspace);
    private static Formula Rank(Formula space) => App("finrank", K, space);

    private static Formula MassBody()
    {
        Formula w = FormulaDsl.Id("W");
        Formula i = FormulaDsl.Id("i");
        Formula predicate = Bind(Lambda, i, I, Rel(new Formula.Apply(Vectors, [i]), InMacro, w));
        Formula indices = new Formula.Apply(Seq(Named("Finset"), Dot, Named("filter")),
            [Parens(predicate), Seq(Named("Finset"), Dot, Named("univ"))]);
        Formula count = new Formula.Apply(Seq(Named("Finset"), Dot, Named("card")), [indices]);
        return OverFamily(Bind(Forall, w, Subspace, Rel(Mass(w), Eq, count)), Instance("Fintype", I), Sp);
    }

    private static Formula SupportedBody()
    {
        Formula w = FormulaDsl.Id("W");
        Formula i = FormulaDsl.Id("i");
        Formula indices = Seq(OpenBrace, Typed(i, I), Sp, Mid, Sp,
            Rel(new Formula.Apply(Vectors, [i]), InMacro, w), CloseBrace);
        Formula span = App("span", K, Seq(Vectors, Sp, Apos, Apos, Sp, indices));
        return OverFamily(Bind(Forall, w, Subspace,
            Rel(App("Supported", Vectors, w), Iff, Rel(span, Eq, w))));
    }

    private static Formula DescentBody()
    {
        Formula v = FormulaDsl.Id("V");
        Formula f = FormulaDsl.Id("F");
        Formula next = Seq(v, Apos);
        Formula spans = Rel(App("span", K, App("range", Vectors)), Eq, Named("top"));
        Formula card = new Formula.Apply(Seq(Named("Fintype"), Dot, Named("card")), [I]);
        Formula available = Rel(card, Minus, Parens(Rel(Rank(E), Minus, Rank(f))));
        Formula massBound = Rel(Rel(D(2), Cdot, Mass(v)), Le,
            Rel(Rel(Parens(available), Plus, D(2)), Plus, Mass(next)));
        Formula deficitBound = Rel(Rel(Parens(available), Minus, Mass(next)), Le,
            Rel(Rel(D(2), Cdot, Parens(Rel(Parens(available), Minus, Mass(v)))), Plus, D(2)));
        Formula conclusion = Bind(Exists, next, Subspace, Seq(
            Rel(next, Le, v), Sp, Land, Sp, App("Supported", Vectors, next), Sp, Land, Sp,
            Rel(Rel(Rank(next), Plus, D(1)), Eq, Rank(v)), Sp, Land, Sp, massBound, Sp, Land, Sp, deficitBound));
        return OverFamily(Seq(spans, Sp, Rightarrow, Sp, Bind(Forall, Seq(v, Sp, f), Subspace, Seq(
            App("Supported", Vectors, v), Sp, Rightarrow, Sp,
            Rel(D(0), Lt, Rank(v)), Sp, Rightarrow, Sp,
            Rel(Mass(f), Eq, Rel(Mass(v), Minus, D(1))), Sp, Rightarrow, Sp, conclusion))),
            Instance("Fintype", I), Sp);
    }

    private static Formula BoundBody()
    {
        Formula r = FormulaDsl.Id("r");
        Formula m = FormulaDsl.Id("m");
        Formula w = FormulaDsl.Id("W");
        Formula nat = Seq(Mathbb, Grp(FormulaDsl.Id("N")));
        Formula rank = Rank(E);
        Formula card = new Formula.Apply(Seq(Named("Fintype"), Dot, Named("card")), [I]);
        Formula remainingMass = Rel(card, Minus, r);
        Formula remainingRank = Rel(rank, Minus, r);
        Formula spans = Rel(App("span", K, App("range", Vectors)), Eq, Named("top"));
        Formula full = Bind(Forall, m, nat, Rel(Rel(m, Le, remainingMass), Rightarrow,
            Bind(Exists, w, Subspace, Rel(
                Rel(Rank(w), Eq, remainingRank), Land, Rel(Mass(w), Eq, m)))));
        Formula bound = Rel(Rel(remainingMass, Plus, D(1)), Lt,
            new Formula.Power(D(2), Rel(remainingRank, Plus, D(1))));
        return OverFamily(Seq(spans, Sp, Rightarrow, Sp,
            Bind(Forall, r, nat, Seq(Rel(r, Le, rank), Sp, Rightarrow, Sp,
                Parens(full), Sp, Rightarrow, Sp, bound))),
            Instance("Fintype", I), Sp);
    }
}
