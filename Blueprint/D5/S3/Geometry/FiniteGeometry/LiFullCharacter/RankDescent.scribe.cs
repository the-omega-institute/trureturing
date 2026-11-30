using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry.LiFullCharacter;

internal sealed class RankDescentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/LiFullCharacter/RankDescent.";
    private static readonly Formula K = FormulaDsl.Id("K");
    private static readonly Formula E = FormulaDsl.Id("E");
    private static readonly Formula I = FormulaDsl.Id("I");
    private static readonly Formula Vectors = FormulaDsl.Id("v");
    private static readonly Formula Subspace = App("Submodule", K, E);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A comparison subspace with one fewer occurrence gives a supported subspace of rank one less with a controlled deficit.",
        H("Rank descent for the mass of a spanning family"),
        Blocks(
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
            Describe.Lean(
                DescribeId.Create("li-full-character-rank-descent"), DeclarationHandle.Create(Prefix + "exists_rankDescent"),
                H("One step of rank descent"), StatementSource.FromAuthor(Disp(DescentBody())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(DefinitionDsl.Text("The family spans the finite-dimensional ambient space. The subspace V is supported and has positive rank. The comparison subspace F has mass exactly one less than V, so their intersection has smaller rank than V. Both mass bounds use the size of the index type minus the codimension of F. All displayed subtractions are in the natural numbers.")),
                    Paragraph(DefinitionDsl.Text("The occurrences outside the sum of V and F span the quotient by that sum. The dimension identity for the sum and intersection, together with inclusion-exclusion on the occurrence indices, gives a lower bound on the mass of the intersection. The span of the occurrences in the intersection has the same mass. Extend this span inside V by independent occurrences until it has rank one less than V. Each added occurrence increases the mass by at least one."))),
                DescribeRole.Theorem))));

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
            Instance("FiniteDimensional", K, E), Sp, Instance("Fintype", I), Sp);
    }
}
