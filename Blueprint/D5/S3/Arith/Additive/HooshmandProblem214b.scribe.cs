using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HooshmandProblem214bDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/HooshmandProblem214b.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Semigroups/hooshmand2026infinitesubfactors");
    private static readonly Formula GroupType = F.Id("G");
    private static readonly Formula Subset = F.Id("A");
    private static readonly Formula Run = F.Id("f");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula J = F.Id("j");
    private static readonly Formula X = F.Id("x");
    private static readonly Formula Index = Iota;
    private static readonly Formula GroupUniverse = TypeInUniverse("u");
    private static readonly Formula IndexUniverse = TypeInUniverse("v");
    private static readonly Formula Stop = F.Id("N");
    private static readonly Formula PrefixEnd = F.Id("n");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite and infinite maximal right subfactor runs for one subset",
        H("Hooshmand's Problem 2.14(b)"),
        Blocks(
            Definition("Greedy", "Greedy choices", GreedyFormula(),
                "The first choice is arbitrary. At each later index the choice lies outside the right translates of the left difference set by all earlier choices."),
            Definition("Covers", "Cover by right translates", CoverFormula(),
                "Each group element belongs to a right translate of the left difference set by one of the choices."),
            Definition("FiniteRSFA", "Finite run at its least stopping index", FiniteFormula(),
                "The indices range from zero through N. All choices together cover the group, and each prefix ending before N leaves an element uncovered."),
            Definition("InfiniteMaximalRSFA", "Infinite maximal run", InfiniteFormula(),
                "An injective sequence of legal choices leaves some element uncovered at each finite prefix. The full sequence covers the group."),
            Describe.Lean(DescribeId.Create("hooshmand-214b-translated-square"),
                DeclarationHandle.Create(Prefix + "exists_add_sq_sub_sq_eq_iff"),
                H("Translated square differences"), StatementSource.FromAuthor(Disp(SquareDifferenceFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For nonzero rational displacement d and target e, take t = (e − d²)/(2d). "
                    + "Substitution gives (t + d)² − t² = e. At zero displacement the difference is always zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("hooshmand-214b-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Two choices and an infinite maximal run"), StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Problem 2.14(b) asks for a single subset that admits both finite and infinite right subfactor algorithm runs, with maximality in the stronger infinite case. "
                    + "Use the multiplicative form of the countably infinite additive group (ℤ/2ℤ) × ℚ × ℚ. "
                    + "The subset consists of the points (0, t, t²) and (1, t, t² + u(t)), where u(0) = 1 and u(t) = t for all other rational t. "
                    + "Membership in the multiplicative translate (A⁻¹A)g corresponds to additive difference membership for x − g. "
                    + "At zero middle displacement, even differences have last coordinate zero and odd differences realize every nonzero last coordinate. "
                    + "For a nonzero middle displacement d, the quadratic difference (t + d)² − t² ranges over all rationals. "
                    + "The origin and (1, 0, 0) therefore give two legal choices with first cover at index one. "
                    + "The infinite run enumerates (0, 0, r) through the rational enumeration. Distinct enumerated points have a nonzero even vertical difference, so each next point is legal and exhibits a failure of its preceding prefix to cover. "
                    + "For any point (e, t, r), use the difference of the sheet point above (e, t) and the origin. The remaining vertical coordinate determines a member of the enumerated fiber whose translate covers the point."))),
                DescribeRole.Theorem, openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("hooshmand-2026-problem-2-14b"), ResolutionKind.Proved))),
        []));

    private static DocumentBlock Definition(string name, string title, Formula statement, string prose) =>
        Describe.Lean(DescribeId.Create("hooshmand-214b-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(statement)),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula TypeInUniverse(string universe) => Seq(Named("Type"), Sp, F.Id(universe));
    private static Formula Apply(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Call(string name, params Formula[] args) => Apply(Named(name), args);
    private static Formula Par(Formula value) => Seq(Open, value, Close);
    private static Formula All(Formula name, Formula type, Formula body) => Bind(Forall, name, type, body);
    private static Formula AllWithInstance(Formula name, Formula type, string typeclass, Formula body) =>
        Seq(Forall, Sp, Par(Seq(name, Sp, Colon, Sp, type)), Sp,
            OpenBracket, Call(typeclass, name), CloseBracket, Comma, Sp, body);
    private static Formula InGroup(Formula body) => AllWithInstance(GroupType, GroupUniverse, "Group", body);
    private static Formula Some(Formula name, Formula type, Formula body) => Bind(Exists, name, type, body);
    private static Formula Bind(Formula quantifier, Formula name, Formula type, Formula body) =>
        Seq(quantifier, Sp, Par(Seq(name, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.And, Par(right));
    private static Formula ImpliesTo(Formula left, Formula right) =>
        new Formula.Logic(Par(left), FormulaLogicOperator.Implies, right);
    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, Par(right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Member(Formula point, Formula set) =>
        new Formula.Relation(point, FormulaRelationOperator.MemberOf, set);
    private static Formula Negated(Formula value) => Seq(Neg, Sp, Par(value));
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula RunOn(Formula domain) => new Formula.TypeArrow(domain, GroupType);
    private static Formula SubsetType() => Call("Set", GroupType);
    private static Formula FiniteIndices() =>
        Call("Fin", new Formula.Binary(Stop, FormulaBinaryOperator.Add, D(1)));
    private static Formula Translate(Formula i) =>
        Mul(Par(Mul(new Formula.Power(Subset, Seq(Minus, D(1))), Subset)),
            Seq(OpenBrace, Apply(Run, i), CloseBrace));
    private static Formula UncoveredPrefix(Formula domain) =>
        Some(X, GroupType, All(I, domain, ImpliesTo(AtMost(I, PrefixEnd), Negated(Member(X, Translate(I))))));

    private static Formula GreedyFormula()
    {
        var choices = All(I, Index, All(J, Index,
            ImpliesTo(Less(I, J), Negated(Member(Apply(Run, J), Translate(I))))));
        return InGroup(AllWithInstance(Index, IndexUniverse, "LT",
            All(Subset, SubsetType(), All(Run, RunOn(Index),
                Equivalent(Call("Greedy", Subset, Run), choices)))));
    }

    private static Formula CoverFormula()
    {
        var coverage = All(X, GroupType, Some(I, Index, Member(X, Translate(I))));
        return InGroup(All(Index, IndexUniverse, All(Subset, SubsetType(), All(Run, RunOn(Index),
            Equivalent(Call("Covers", Subset, Run), coverage)))));
    }

    private static Formula FiniteFormula()
    {
        var indices = FiniteIndices();
        var earlierPrefixes = All(PrefixEnd, indices,
            ImpliesTo(Less(Seq(PrefixEnd, Dot, Named("val")), Stop), UncoveredPrefix(indices)));
        return InGroup(All(Subset, SubsetType(), All(Stop, Naturals, All(Run, RunOn(indices),
            Equivalent(Call("FiniteRSFA", Subset, Stop, Run),
                And(Call("Greedy", Subset, Run), And(Call("Covers", Subset, Run), earlierPrefixes)))))));
    }

    private static Formula InfiniteFormula()
    {
        var prefixes = All(PrefixEnd, Naturals, UncoveredPrefix(Naturals));
        return InGroup(All(Subset, SubsetType(), All(Run, RunOn(Naturals),
            Equivalent(Call("InfiniteMaximalRSFA", Subset, Run),
                And(Call("Injective", Run), And(Call("Greedy", Subset, Run),
                    And(Call("Covers", Subset, Run), prefixes)))))));
    }

    private static Formula SquareDifferenceFormula()
    {
        var d = F.Id("d");
        var e = F.Id("e");
        var t = F.Id("t");
        var rationals = Seq(Mathbb, Grp(F.Id("Q")));
        var shifted = new Formula.Binary(t, FormulaBinaryOperator.Add, d);
        var difference = new Formula.Binary(new Formula.Power(Par(shifted), D(2)),
            FormulaBinaryOperator.Subtract, new Formula.Power(t, D(2)));
        var left = Some(t, rationals, new Formula.Relation(difference, FormulaRelationOperator.Equal, e));
        var right = new Formula.Logic(
            new Formula.Relation(d, FormulaRelationOperator.NotEqual, D(0)), FormulaLogicOperator.Or,
            new Formula.Relation(e, FormulaRelationOperator.Equal, D(0)));
        return All(d, rationals, All(e, rationals, Equivalent(Par(left), right)));
    }

    private static Formula ResultFormula()
    {
        var group = F.Id("group");
        var g = F.Id("g");
        var finite = Some(Run, RunOn(Call("Fin", D(2))),
            Call("FiniteRSFA", GroupType, group, Subset, D(1), Run));
        var infinite = Some(g, RunOn(Naturals),
            Call("InfiniteMaximalRSFA", GroupType, group, Subset, g));
        var subset = Some(Subset, SubsetType(),
            And(Call("Nonempty", Subset), And(finite, infinite)));
        return Some(GroupType, Named("Type"), Some(group, Call("Group", GroupType),
            And(Call("Infinite", GroupType), And(Call("Countable", GroupType), subset))));
    }
}
