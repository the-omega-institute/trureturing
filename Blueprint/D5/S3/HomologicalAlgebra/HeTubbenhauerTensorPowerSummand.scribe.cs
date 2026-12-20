using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra;

internal sealed class HeTubbenhauerTensorPowerSummandDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/HomologicalAlgebra/HeTubbenhauerTensorPowerSummand.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/he2025tensor");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A tensor power of an identity-reflecting representation of a finite monoid has a nonzero invariant direct summand on which every nonunit acts by zero.",
        H("He–Tubbenhauer Conjecture 3A.2"),
        Blocks(
            Node("HasIndSummand", "A direct summand extended by zero from the units", SummandDefinition(),
                "In arXiv:2508.04054v1, §3A, p. 11 (DOI 10.48550/arXiv.2508.04054), Ind(W) has the action of W on the group of units and zero action on every nonunit. Here A is the diagonal action on TensorPower k n V. The witness hL makes L invariant, IsCompl states that L and C are complementary, and C is invariant as well. W is a representation on L itself and is equal to the restriction of the action on L along Units.coeHom M.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim", "The natural-degree statement", IffTo(V("claim"), ClaimBody()),
                "Conjecture 3A.2 asks for a summand of the form Ind(W) in some tensor power. The field is algebraically closed of arbitrary characteristic, the monoid is finite, and the representation is finite dimensional and unital. The only action hypothesis is that an element acting as the identity is the monoid identity. The degree ranges over the natural numbers and the summand is required to be nonzero.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result", "Existence of the unit-induced summand", ClaimBody(),
                "For a nonzero input, every nonunit acts singularly. Kernel and image-annihilator slots give a normalized pure tensor and product covector in the same positive degree. Matrix-coefficient interpolation on the units splits the regular representation in a finite sum of tensor powers. Tensoring with the normalized pair gives a split regular action extended by zero. Compressing the resulting projection to a single component yields an equivariant endomorphism with a nonzero eigenvalue. The stable range and kernel give the requested invariant decomposition in that positive degree. For the zero representation, the identity hypothesis forces the monoid to be trivial. Degree zero is the coefficient field and supplies the summand, while every positive tensor power is zero.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("he-tubbenhauer-2025-unit-induced-tensor-summand"),
                    ResolutionKind.Proved)),
            Paragraph(Text("The monoid counting application, equation (3A.1) of the paper, remains unformalized here. The existing TensorNullSummand.result treats Conjecture 4.2 for singular nonunital semigroup representations, including their separate indecomposable-summand ratio limit.")))));

    private static DocumentBlock Node(string name, string title, Formula statement, string prose,
        DescribeRole role, AssessedProvenance provenance,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create(name.ToLowerInvariant()), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula SummandDefinition()
    {
        Formula k = V("k"), m = V("M"), space = V("V"), rho = V("rho"), n = V("n");
        Formula action = V("A"), l = V("L"), c = V("C"), invariant = V("hL"), w = V("W");
        Formula subspace = Call("Submodule", k, Call("TensorPower", k, n, space));
        Formula onL = App(Qualified("A", "subrepresentation"), l, invariant);
        Formula restriction = App(Qualified("Representation", "comp"), onL,
            App(Qualified("Units", "coeHom"), m));
        Formula zeroOnNonunits = All("m", m,
            ImpliesTo(new Formula.Not(Call("IsUnit", V("m"))), EqTo(App(onL, V("m")), D(0))));
        Formula induced = Some("W", Call("Representation", k, Call("Units", m), l),
            And(EqTo(restriction, w), zeroOnNonunits));
        Formula splitting = And(NeTo(l, Perp),
            And(Call("IsCompl", l, c), And(Invariant(c), induced)));
        Formula witnesses = Some("L", subspace, Some("C", subspace, Some("hL", Invariant(l), splitting)));
        Formula body = Seq(V("let"), Sp, action, Sp, Colon, Eq, Sp,
            Call("tensorPowerRep", rho, n), Comma, Sp, witnesses);
        Formula definition = All("rho", Call("Representation", k, m, space),
            All("n", N(), IffTo(Call("HasIndSummand", rho, n), body)));
        return All("k", V("Type"), All("M", V("Type"), All("V", V("Type"),
            Inst(Call("Field", k), Inst(Call("Monoid", m),
            Inst(Call("AddCommGroup", space), Inst(Call("Module", k, space), definition)))))));

        Formula Invariant(Formula submodule) => All("m", m,
            new Formula.Relation(submodule, FormulaRelationOperator.LessThanOrEqual,
                App(Qualified("Submodule", "comap"), App(action, V("m")), submodule)));
    }

    private static Formula ClaimBody()
    {
        Formula k = V("k"), m = V("M"), space = V("V"), rho = V("rho");
        Formula reflectsOne = All("m", m, ImpliesTo(EqTo(App(rho, V("m")), D(1)), EqTo(V("m"), D(1))));
        Formula summand = Some("n", N(), Call("HasIndSummand", rho, V("n")));
        Formula body = All("rho", Call("Representation", k, m, space), ImpliesTo(reflectsOne, summand));
        return All("k", Seq(V("Type"), Sp, V("u")),
            All("M", Seq(V("Type"), Sp, V("v")),
            All("V", Seq(V("Type"), Sp, V("w")),
            Inst(Call("Field", k), Inst(Call("IsAlgClosed", k),
            Inst(Call("Monoid", m), Inst(Call("Finite", m),
            Inst(Call("AddCommGroup", space), Inst(Call("Module", k, space),
            Inst(Call("FiniteDimensional", k, space), body))))))))));
    }

    private static Formula V(string name) => F.Id(name);
    private static Formula N() => Seq(Mathbb, Grp(V("N")));
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula App(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
    private static Formula Qualified(string owner, string name) =>
        Seq(V(owner), Dot, Operatorname, Grp(V(name)));
    private static Formula All(string name, Formula type, Formula body) => Binder(Forall, name, type, body);
    private static Formula Some(string name, Formula type, Formula body) => Binder(Exists, name, type, body);
    private static Formula Binder(Formula quantifier, string name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(V(name), Colon, Sp, type)), Comma, Sp, body);
    private static Formula Inst(Formula type, Formula body) => Seq(OpenBracket, type, CloseBracket, Sp, body);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.And, Parenthesized(b));
    private static Formula ImpliesTo(Formula a, Formula b) =>
        new Formula.Logic(Parenthesized(a), FormulaLogicOperator.Implies, Parenthesized(b));
    private static Formula IffTo(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, Parenthesized(b));
    private static Formula EqTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula NeTo(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.NotEqual, b);
}
