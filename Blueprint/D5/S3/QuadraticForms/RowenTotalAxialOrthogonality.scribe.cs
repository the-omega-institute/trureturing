using System.Collections.Generic;
using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class RowenTotalAxialOrthogonalityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/RowenTotalAxialOrthogonality.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuadraticForms/rowen2026axialradical");

    private static readonly Formula Q = Seq(Mathbb, Grp(F.Id("Q")));
    private static readonly Formula N = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Carrier = Arrow(Call("Fin", D(3)), Q);
    private static readonly Formula Multiplication = Call("LinearMap", Q, Parens(Carrier),
        Call("Module.End", Q, Parens(Carrier)));
    private static readonly Formula SpectrumType = Call("Finset", Q);
    private static readonly Formula AxisSetType = Call("Set", Parens(Carrier));
    private static readonly Formula RelationType =
        Arrow(Parens(Carrier), Arrow(Parens(Carrier), Name("Prop")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-dimensional rational primitive axial algebra has total canonical orthogonality.",
        H("An axial algebra with total canonical orthogonality"),
        Blocks(
            Definition("axis", "IsAxis", "Axes for the four-scalar spectrum", IsAxisFormula(),
                "Rowen's nonzero idempotent condition and the annihilating polynomial of left multiplication "
                + "are specialized to the spectrum {0, 1, 2, 3}. Endomorphism multiplication is composition."),
            Definition("basic-fusion", "BasicFusion", "The three basic fusion rules", BasicFusionFormula(),
                "The join of the actual 0- and 1-eigenspaces is their sum as rational subspaces. "
                + "The three clauses give closure of the 0-eigenspace, closure of the sum, and preservation "
                + "of each eigenspace under left multiplication by an element of the sum."),
            Definition("admissible", "Admissible", "Orthogonality in Rowen's sense", AdmissibleFormula(),
                "Different eigenspaces at a chosen axis are orthogonal. The relation is symmetric "
                + "and closed under finite linear combinations, and transfers any left multiplication "
                + "from the second argument to the first."),
            Definition("canonical", "canonical", "Minimal orthogonality", CanonicalFormula(),
                "Intersect every relation satisfying the four conditions. The clauses are preserved "
                + "under intersection, so this is the least relation described by Rowen. Symmetry "
                + "gives both directions of the multiplication transfer and allows linear "
                + "combinations in either argument, as in the staged definition."),
            Definition("claim", "claim", "The three-dimensional rational witness claim",
                Logic(Name("claim"), FormulaLogicOperator.Iff, ClaimBody()),
                "The present construction answers Rowen's Question 5.1(3) with a witness over the rationals. "
                + "It fixes the dimension and spectrum and requires vanishing zero eigenspaces. The map L "
                + "is bilinear and gives multiplication by L(x,y). The finite set X consists of primitive axes "
                + "whose zero eigenspaces vanish. Generates requires every multiplication-closed subspace "
                + "containing X to be the whole space. The set in the final equality is the radical of the "
                + "canonical relation.", AssessedProvenance.FromRepo(Source)),
            Describe.Lean(DescribeId.Create("rowen-total-canonical-orthogonality-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The canonical relation can be total"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take the standard basis a, b, c as idempotents. Define ab = 2a + 2b, "
                        + "ac = 2a + 2c, and bc = 2b + 3c, and extend by commutativity and bilinearity. "
                        + "The eigenbases at a, b, and c are respectively (a, b + 2a, c + 2a), "
                        + "(b, a + 2b, b + c), and (c, a + 2c, b + 3c), with eigenvalues "
                        + "(1, 2, 2), (1, 2, 3), and (1, 2, 2). The only eigenvectors at eigenvalue 1 "
                        + "are on the axis line, and the zero eigenspace vanishes. Left multiplication "
                        + "by any vector on the axis line preserves each eigenspace. The chosen axes "
                        + "X = {a, b, c} generate the algebra because they form a basis.")),
                    Paragraph(Text(
                        "Write v = a + 2b, w = b + c, u = a + 2c, and z = b + 3c. In any admissible "
                        + "relation, the b-eigenspaces show that v is orthogonal to both w and b, hence "
                        + "to c. The c-eigenspaces give orthogonality of c to u and z. The identity "
                        + "v - u - 2z = -8c forces c to be orthogonal to itself and, by the c-eigenbasis, "
                        + "to every vector. The vectors orthogonal to the whole space form a subspace "
                        + "closed under all left multiplications by the transfer rule (Rowen, Lemma 3.5). "
                        + "The products ac and bc then put "
                        + "a and b in that subspace, so it is the whole space."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("rowen-2026-total-axial-orthogonality"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock.Describe Definition(
        string id, string declaration, string title, Formula statement, string prose,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(DescribeId.Create("rowen-orthogonality-" + id),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance ?? AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula IsAxisFormula()
    {
        var l = F.Id("L");
        var x = F.Id("x");
        Formula Factor(byte k) => Parens(Seq(At(l, x), Sp, Minus, Sp, D(k), Cdot, Sp, D(1)));
        return All("L", Multiplication, All("x", Carrier,
            Logic(Call("IsAxis", l, x), FormulaLogicOperator.Iff,
                And(Rel(x, FormulaRelationOperator.NotEqual, D(0)),
                    Equal(At(l, x, x), x),
                    Equal(Seq(Factor(0), Factor(1), Factor(2), Factor(3)), D(0))))));
    }

    private static Formula BasicFusionFormula()
    {
        var s = F.Id("S");
        var l = F.Id("L");
        var x = F.Id("x");
        var u = F.Id("u");
        var v = F.Id("v");
        var r = F.Id("r");
        var zero = Eigenspace(l, x, D(0));
        var sum = Call("Max.max", zero, Eigenspace(l, x, D(1)));
        Formula Fusion(Formula left, Formula right, Formula target) =>
            All("u", Carrier, Imp(InSet(u, left),
                All("v", Carrier, Imp(InSet(v, right), InSet(At(l, u, v), target)))));
        return All("S", SpectrumType, All("L", Multiplication, All("x", Carrier,
            Logic(Call("BasicFusion", s, l, x), FormulaLogicOperator.Iff,
                And(Fusion(zero, zero, zero), Fusion(sum, sum, sum),
                    All("r", Q, Imp(InSet(r, s),
                        Fusion(sum, Eigenspace(l, x, r), Eigenspace(l, x, r)))))))));
    }

    private static Formula AdmissibleFormula()
    {
        var s = F.Id("S");
        var l = F.Id("L");
        var axes = F.Id("X");
        var relation = F.Id("R");
        var mu = F.Id("mu");
        var nu = F.Id("nu");
        var x = F.Id("x");
        var u = F.Id("u");
        var y = F.Id("y");
        var v = F.Id("v");
        var n = F.Id("n");
        var f = F.Id("f");
        var t = F.Id("t");
        var w = F.Id("w");
        var i = F.Id("i");
        var indices = Call("Fin", n);

        var seeds = AllIn("x", Carrier, axes,
            AllIn("mu", Q, s, AllIn("nu", Q, s,
                Imp(Rel(mu, FormulaRelationOperator.NotEqual, nu),
                    AllIn("u", Carrier, Eigenspace(l, x, mu),
                        AllIn("v", Carrier, Eigenspace(l, x, nu), At(relation, u, v)))))));
        var symmetry = All("u", Carrier, All("v", Carrier,
            Logic(At(relation, u, v), FormulaLogicOperator.Iff, At(relation, v, u))));
        var sum = Seq(new Formula.Subscript(Sum, Seq(i, Sp, InMacro, Sp, indices)), Sp,
            Parens(Seq(At(t, i), Cdot, Sp, At(f, i))));
        var linearity = All("n", N, All("f", Arrow(indices, Parens(Carrier)),
            All("t", Arrow(indices, Q), All("w", Carrier,
                Imp(All("i", indices, At(relation, At(f, i), w)), At(relation, sum, w))))));
        var transfer = All("u", Carrier, All("y", Carrier, All("v", Carrier,
            Imp(At(relation, u, At(l, y, v)), At(relation, At(l, y, u), v)))));
        return All("S", SpectrumType, All("L", Multiplication, All("X", AxisSetType,
            All("R", RelationType, Logic(Call("Admissible", s, l, axes, relation),
                FormulaLogicOperator.Iff, And(seeds, symmetry, linearity, transfer))))));
    }

    private static Formula CanonicalFormula()
    {
        var s = F.Id("S");
        var l = F.Id("L");
        var axes = F.Id("X");
        var u = F.Id("u");
        var v = F.Id("v");
        var relation = F.Id("R");
        var definition = All("R", RelationType,
            Imp(Call("Admissible", s, l, axes, relation), At(relation, u, v)));
        var sameRelation = Logic(Call("canonical", s, l, axes, u, v),
            FormulaLogicOperator.Iff, definition);
        return All("S", SpectrumType, All("L", Multiplication, All("X", AxisSetType,
            All("u", Carrier, All("v", Carrier, sameRelation)))));
    }

    private static Formula ClaimBody()
    {
        var s = F.Id("S");
        var l = F.Id("L");
        var axes = F.Id("X");
        var x = F.Id("x");
        var y = F.Id("y");
        var mu = F.Id("mu");
        var nu = F.Id("nu");
        var spectrum = new Formula.SetLiteral([D(0), D(1), D(2), D(3)]);
        var unitDifferences = All("mu", Q, Imp(InSet(mu, s), All("nu", Q, Imp(InSet(nu, s),
            Imp(Rel(mu, FormulaRelationOperator.NotEqual, nu),
                Call("IsUnit", Seq(mu, Sp, Minus, Sp, nu)))))));
        var commutativity = All("x", Carrier, All("y", Carrier, Equal(At(l, x, y), At(l, y, x))));
        var axisConditions = All("x", Carrier, Imp(InSet(x, axes),
            And(Call("IsAxis", l, x),
                Equal(Eigenspace(l, x, D(0)), Name("Bot.bot")),
                Equal(Eigenspace(l, x, D(1)), Call("Submodule.span", Q, new Formula.SetLiteral([x]))),
                Call("BasicFusion", s, l, x))));
        var canonical = Call("canonical", s, l, axes);
        var radical = Seq(OpenBrace, Typed(x, Carrier), Sp, Bar, Sp,
            All("y", Carrier, Call("canonical", s, l, axes, x, y)), CloseBrace);

        var body = Some("L", Multiplication, Some("X", AxisSetType, And(
            Call("Nontrivial", Parens(Carrier)),
            Call("FaithfulSMul", Q, Parens(Carrier)),
            Equal(Call("Module.finrank", Q, Parens(Carrier)), D(3)),
            InSet(D(0), s),
            InSet(D(1), s),
            Call("IsUnit", Parens(Typed(D(2), Q))),
            unitDifferences,
            commutativity,
            Call("Set.Finite", axes),
            Call("OmegaMath.RationalSpinFactor.Generates", l, axes),
            axisConditions,
            Call("Admissible", s, l, axes, canonical),
            Equal(radical, Name("Set.univ")))));
        return Seq(Name("let"), Sp, Typed(s, SpectrumType), Sp, Colon, Eq, Sp, spectrum,
            Comma, Sp, body);
    }

    private static Formula Eigenspace(Formula l, Formula x, Formula r) =>
        Call("Module.End.eigenspace", At(l, x), r);

    private static Formula Name(string name)
    {
        var parts = new List<Formula>();
        foreach (var part in name.Split('.'))
        {
            if (parts.Count > 0) parts.Add(Dot);
            parts.Add(F.Id(part));
        }
        return Seq(Operatorname, Grp(Seq([.. parts])));
    }

    private static Formula At(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => At(Name(name), args);
    private static Formula Parens(Formula body) => Seq(Open, body, Close);
    private static Formula Typed(Formula value, Formula type) => Seq(value, Colon, Sp, type);
    private static Formula Arrow(Formula domain, Formula codomain) => new Formula.TypeArrow(domain, codomain);
    private static Formula Bind(Formula quantifier, string name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Parens(Typed(F.Id(name), type)), Comma, Sp, Parens(body));
    private static Formula All(string name, Formula type, Formula body) => Bind(Forall, name, type, body);
    private static Formula AllIn(string name, Formula type, Formula set, Formula body) =>
        All(name, type, Imp(InSet(F.Id(name), set), body));
    private static Formula Some(string name, Formula type, Formula body) => Bind(Exists, name, type, body);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Equal(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula InSet(Formula element, Formula set) => Rel(element, FormulaRelationOperator.MemberOf, set);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Parens(left), op, Parens(right));
    private static Formula Imp(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Implies, right);

    private static Formula And(params Formula[] clauses)
    {
        var result = clauses[^1];
        for (var i = clauses.Length - 2; i >= 0; i--)
            result = Logic(clauses[i], FormulaLogicOperator.And, result);
        return result;
    }
}
