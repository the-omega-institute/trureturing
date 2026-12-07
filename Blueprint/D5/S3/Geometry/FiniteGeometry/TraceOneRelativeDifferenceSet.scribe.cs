using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class TraceOneRelativeDifferenceSetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/TraceOneRelativeDifferenceSet.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative trace-one sets have exact affine fibre and ordered ratio counts over every finite field extension.",
        H("Relative trace-one sets"),
        Blocks(
            Node("jointTrace", "The joint trace map", DescribeRole.Definition,
                "Let F and E be finite fields with a specified F-algebra structure on E. "
                + "Write T for the relative trace from E to F, q for the cardinality of F, "
                + "and m for the F-dimension of E. For a in E, jointTrace(a) sends y to "
                + "the ordered pair (T(y), T(a*y)). This is an F-linear map to F x F."),
            Node("traceOne", "The same trace-one unit set", DescribeRole.Definition,
                "The set R consists of units x of E for which T(x)=1. Its ambient group "
                + "is E multiplicative units. A field element with trace one is nonzero, "
                + "so the unit condition removes no trace-one element."),
            Node("ratioFiber", "Ordered ratios", DescribeRole.Definition,
                "For g in E multiplicative units, ratioFiber(g) consists of ordered pairs "
                + "(x,y) of units such that x and y both belong to R and x/y=g. The order "
                + "of the pair and the orientation x/y are fixed."),
            Node("jointTrace_surjective", "Independent relative trace forms", DescribeRole.Theorem,
                "For every a outside the image of the specified algebra map F to E, "
                + "jointTrace(a) is surjective. Finite fields are perfect, so the trace "
                + "pairing is nondegenerate. Choose t with T(t)=1 using trace surjectivity. "
                + "If y mapped to T(a*y) vanished on ker(T), then applying it to "
                + "y-T(y)*t would give T(a*y)=T(y)*T(a*t) for every y. Nondegeneracy "
                + "would force a to be the image of T(a*t), a contradiction. Thus there "
                + "is v with T(v)=0 and T(a*v) nonzero. The element "
                + "u*t + ((w-u*T(a*t))/T(a*v))*v maps to every prescribed (u,w)."),
            Node("card_jointTrace_fiber", "Every affine joint fibre", DescribeRole.Theorem,
                "For every a in E and every u,v in F, the number of y in E with "
                + "T(y)=u and T(a*y)=v is q^(m-2) if a is outside the base-field image. "
                + "If a is the image of c in F, the count is q^(m-1) when v=c*u and "
                + "zero otherwise. The scalar c is unique because the algebra map is "
                + "injective. These fibres are in E, including zero: imposing units "
                + "at target (0,0) would change the count. For a surjective linear map, "
                + "the existing affine-fibre equivalence identifies every fibre with "
                + "its kernel. Rank-nullity and finite vector-space cardinality give "
                + "the exponents m-1 and m-2."),
            Node("card_ratioFiber", "All ordered ratio multiplicities", DescribeRole.Theorem,
                "For every unit g of E, the ordered ratio count is q^(m-1) at g=1, "
                + "zero at a nonidentity g in the embedded base field, and q^(m-2) "
                + "outside that field. The equivalence sends a pair (x,y) with x/y=g "
                + "to y in the joint fibre at (1,1), and sends y back to (g*y,y). "
                + "Every statement includes characteristic dividing m; no argument "
                + "uses T(1) nonzero. There is no lower bound m>=2 in these statements. "
                + "When m=1 the trace is the identity under the algebra equivalence, "
                + "R is the singleton consisting of one, and the off-base case is empty. "
                + "For m>=2 these are the classical relative difference-set parameters "
                + "with forbidden group F multiplicative units; no novelty claim is made."),
            Paragraph(Text("The cardinality of R is q^(m-1): the diagonal map x to "
                + "(x,x) identifies R with ratioFiber(1), whose count is the identity "
                + "case of card_ratioFiber. Finiteness of F is derived from finiteness "
                + "of E using the injective algebra map. The remaining field and algebra "
                + "structures specify the trace and its scalar field; finite fields "
                + "supply finite dimension and separability. No separate rank, trace-of-one, "
                + "or positive-degree hypothesis is assumed. Subtraction in the natural "
                + "exponents is truncated natural subtraction.")),
            Paragraph(Text("Lukas Kölsch, A new family of abelian difference sets "
                + "disproving the multiplier conjecture, arXiv:2612.07668v1, Section 2.2, "
                + "Theorem 7 and equation (2), recalls the classical relative difference "
                + "set with q=Q, m the relative degree and K=q^(m-1). The present "
                + "repo-derived proofs construct the joint trace witnesses and the actual "
                + "ordered-pair equivalence from pinned Mathlib trace and fibre APIs. "
                + "This is a formalization of known mathematics, with the complete affine "
                + "classification and degree-one boundary explicit. The classical sources "
                + "cited there are provenance references, without an independent source "
                + "verification claim here. Source: https://arxiv.org/html/2612.07668v1")))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create("relative-trace-one-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Statement(declaration)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Statement(string declaration)
    {
        Formula a = F.Id("a"), x = F.Id("x"), y = F.Id("y"), g = F.Id("g"),
            u = F.Id("u"), v = F.Id("v"), c = F.Id("c"), p = F.Id("p");
        Formula body = declaration switch
        {
            "jointTrace" => All(a, EE, All(y, EE, Eqn(Joint(a, y), Pair(Trace(y), Trace(Mul(a, y)))))),
            "traceOne" => All(x, Units, IffOf(Member(x, R), Eqn(Trace(Call("val", x)), F.D(1)))),
            "ratioFiber" => All(g, Units, Eqn(Ratio(g), Subtype(p, Product(Units, Units),
                And(Member(Fst(p), R), And(Member(Snd(p), R), Eqn(Div(Fst(p), Snd(p)), g)))))),
            "jointTrace_surjective" => All(a, EE, Imp(NotOf(Member(a, Base)),
                Call("Surjective", Call("jointTrace", FF, EE, a)))),
            "card_jointTrace_fiber" => All(a, EE, All(u, FF, All(v, FF,
                And(All(c, FF, Imp(Eqn(Call("algebraMap", FF, EE, c), a),
                    And(Imp(Eqn(v, Mul(c, u)), Eqn(Card(Fiber(a, u, v)), Count(1))),
                        Imp(NotOf(Eqn(v, Mul(c, u))), Eqn(Card(Fiber(a, u, v)), F.D(0)))))),
                    Imp(NotOf(Member(a, Base)), Eqn(Card(Fiber(a, u, v)), Count(2))))))),
            "card_ratioFiber" => All(g, Units,
                And(Imp(Eqn(g, F.D(1)), Eqn(Card(Ratio(g)), Count(1))),
                    And(Imp(And(NotOf(Eqn(g, F.D(1))), Member(Call("val", g), Base)),
                            Eqn(Card(Ratio(g)), F.D(0))),
                        Imp(NotOf(Member(Call("val", g), Base)), Eqn(Card(Ratio(g)), Count(2)))))),
            _ => throw new System.InvalidOperationException(declaration)
        };
        return Disp(BaseBinder(body));
    }
    private static Formula FF => F.Id("F");
    private static Formula EE => F.Id("E");
    private static Formula Units => Call("Units", EE);
    private static Formula R => Call("traceOne", FF, EE);
    private static Formula Base => Call("range", Call("algebraMap", FF, EE));
    private static Formula Trace(Formula x) => Call("trace", FF, EE, x);
    private static Formula Joint(Formula a, Formula y) => Call("jointTrace", FF, EE, a, y);
    private static Formula Ratio(Formula g) => Call("ratioFiber", FF, EE, g);
    private static Formula Fiber(Formula a, Formula u, Formula v) =>
        Subtype(F.Id("y"), EE, Eqn(Joint(a, F.Id("y")), Pair(u, v)));
    private static Formula Count(byte k) => new Formula.Power(Card(FF),
        new Formula.Binary(Call("finrank", FF, EE), FormulaBinaryOperator.Subtract, F.D(k)));
    private static Formula BaseBinder(Formula body) => All(FF, Named("Type"), All(EE, Named("Type"),
        Seq(OpenBracket, Call("Field", FF), CloseBracket, Sp,
            OpenBracket, Call("Field", EE), CloseBracket, Sp,
            OpenBracket, Call("Finite", EE), CloseBracket, Sp,
            OpenBracket, Call("Algebra", FF, EE), CloseBracket, Comma, Sp, body)));
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Call(string name, params Formula[] args) => new Formula.Apply(Named(name), [.. args]);
    private static Formula Eqn(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Member(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.MemberOf, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.And, Paren(b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Implies, Paren(b));
    private static Formula IffOf(Formula a, Formula b) => new Formula.Logic(Paren(a), FormulaLogicOperator.Iff, Paren(b));
    private static Formula NotOf(Formula a) => new Formula.Not(Paren(a));
    private static Formula All(Formula x, Formula type, Formula body) => Seq(Forall, Sp, x, Colon, Sp, type, Comma, Sp, body);
    private static Formula Paren(Formula x) => Seq(Open, x, Close);
    private static Formula Pair(Formula a, Formula b) => Paren(Seq(a, Comma, Sp, b));
    private static Formula Product(Formula a, Formula b) => Seq(a, Sp, Times, Sp, b);
    private static Formula Fst(Formula x) => Seq(Paren(x), Dot, F.D(1));
    private static Formula Snd(Formula x) => Seq(Paren(x), Dot, F.D(2));
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Div(Formula a, Formula b) => new Formula.Fraction(a, b);
    private static Formula Card(Formula x) => Call("NatCard", x);
    private static Formula Subtype(Formula x, Formula type, Formula condition) => Call("Subtype",
        Seq(Paren(Seq(x, Colon, Sp, type)), Sp, Mapsto, Sp, condition));
}
