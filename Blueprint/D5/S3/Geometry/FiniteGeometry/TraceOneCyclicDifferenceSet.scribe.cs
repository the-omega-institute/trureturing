using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class TraceOneCyclicDifferenceSetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/TraceOneCyclicDifferenceSet.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cyclic exponent equivalence transports the relative trace-one set and identifies its forbidden subgroup by the norm.",
        H("Cyclic relative trace-one difference sets"),
        Blocks(
            Node("step", "The forbidden step", DescribeRole.Definition,
                "For finite fields E/F with the specified algebra map, put "
                + "M=(card(E)-1)/(card(F)-1), using natural division. If q=card(F) "
                + "and m is the relative dimension, then card(E)=q^m."),
            Node("cyclicSet", "One fixed exponent coordinate", DescribeRole.Definition,
                "Let e be a multiplicative equivalence from Multiplicative(ZMod N) "
                + "to E multiplicative units. Define R in ZMod N by requiring the "
                + "relative trace of e(i) to equal one. The upstream cyclic-group "
                + "equivalence can be chosen from a generator of the finite-field "
                + "unit group, with N=card(E)-1. All statements use this same e and R."),
            Node("differenceFiber", "Ordered cyclic differences", DescribeRole.Definition,
                "For s in ZMod N the fibre consists of ordered pairs (i,j) in R x R "
                + "with i-j=s. The exponent equivalence sends this difference to "
                + "e(i)/e(j), preserving the order of both coordinates."),
            Node("forbidden_iff", "The actual forbidden subgroup", DescribeRole.Theorem,
                "For every i in ZMod N, e(i) lies in the embedded base field if and "
                + "only if i=M*j for some j in ZMod N. The finite-field norm satisfies "
                + "algebraMap(norm(y))=y^M and is surjective on units. Thus the "
                + "embedded base units are exactly the M-th powers of extension "
                + "units. Transporting powers through e gives precisely the stated "
                + "multiples, rather than merely comparing subgroup cardinalities."),
            Node("card_differenceFiber", "Every cyclic difference multiplicity", DescribeRole.Theorem,
                "Write q=card(F) and m=dim_F(E). The ordered difference count in "
                + "the same R is q^(m-1) at s=0, zero at every nonzero multiple of M, "
                + "and q^(m-2) elsewhere. This follows from an equivalence of the "
                + "ordered difference fibre with the relative trace-one ratio fibre. "
                + "There is no restriction on characteristic and no lower bound on m. "
                + "For m=1 the off-base branch is empty; the usual nondegenerate "
                + "relative difference-set terminology applies when m>=2."),
            Node("reduction_injOn", "Reduction separates trace-one exponents", DescribeRole.Theorem,
                "For a divisor M of N equal to the norm step, reduction from ZMod N "
                + "to ZMod M is injective on R. Its kernel is exactly the multiples "
                + "of M: this follows by lifting an element to an integer and applying "
                + "the integer divisibility criterion for zero in ZMod M. Two distinct "
                + "members of R with the same reduction would therefore produce a "
                + "nonzero forbidden difference, contradicting its zero multiplicity."),
            Node("step_dvd", "The forbidden step divides the exponent modulus", DescribeRole.Theorem,
                "The norm on units is surjective, so card(F)-1 divides card(E)-1. "
                + "The given cyclic equivalence identifies N with card(E)-1. Natural "
                + "division therefore gives M dividing N."),
            Node("jointFiber", "Both quotient coordinates of one difference", DescribeRole.Definition,
                "Given an additive equivalence c from ZMod N to A x B, jointFiber(s,t) "
                + "consists of ordered pairs in R whose difference maps to (s,t)."),
            Node("projectionFiber", "The first quotient coordinate", DescribeRole.Definition,
                "For the same equivalence c, projectionFiber(s) consists of ordered "
                + "pairs in R for which the first coordinate of c(i-j) equals s."),
            Node("card_jointFiber", "Joint coordinates have a unique cyclic lift", DescribeRole.Theorem,
                "The joint fibre at (s,t) has exactly the original difference count "
                + "at c inverse applied to (s,t). This retains both coordinates of "
                + "the same ordered pair and uses injectivity of c. This identity "
                + "does not require E to be finite."),
            Node("card_projectionFiber", "Forgetting the second coordinate", DescribeRole.Theorem,
                "Assume every lift c inverse of (s,t), for every t "
                + "in B, lies outside the subgroup of M-multiples. The number of "
                + "ordered pairs with first difference coordinate s is then "
                + "card(B)*q^(m-2). Finiteness of E makes its unit group finite; "
                + "the exponent equivalence e therefore makes ZMod N finite. "
                + "The injection b mapped to c inverse of (0,b) then makes B finite, "
                + "so finiteness of B is derived. An equivalence partitions this fibre by the "
                + "actual second difference coordinate, and each joint fibre has "
                + "the same off-base multiplicity. Separate attainability claims "
                + "are never combined as though they came from one pair."),
            Paragraph(Text("The generic cardinalities follow without companion bindings. "
                + "The restriction of i mapped to e(ofAdd(i)) identifies R with the "
                + "trace-one units, which identify with ratioFiber(1) by x mapped to "
                + "(x,x). Thus card(R)=q^(m-1). For the forbidden subgroup, let u be "
                + "Units.map(algebraMap F E). Its injectivity follows from that of the "
                + "algebra map. A unit g belongs to its image exactly when its value "
                + "belongs to the base-field image: a nonzero base preimage c is sent "
                + "back to Units.mk0(c). The same exponent equivalence, restricted "
                + "using forbidden_iff, identifies the M-multiples with range(u). "
                + "MonoidHom.ofInjective and Nat.card_units then give card(F)-1. "
                + "These arguments apply to every extension and every supplied e, "
                + "including degree one. Natural division in step is exact because "
                + "the onto norm implies card(F)-1 divides card(E)-1.")),
            Paragraph(Text("Lukas Kölsch, arXiv:2612.07668v1, Section 2.2, Theorem 7 "
                + "and equation (2), states the classical counts with Q=q and "
                + "K=q^(m-1); Lemma 8 gives reduction injectivity. These source "
                + "statements are known mathematics. The formulas here use the "
                + "specified algebra map and one cyclic equivalence, with no "
                + "assumed subgroup identification. The joint quotient formulas "
                + "are repo-derived consequences of the same ordered differences. "
                + "Source: https://arxiv.org/html/2612.07668v1")),
            Paragraph(Text("For the concrete application take F=GaloisField 2 4 and "
                + "E=FiniteField.Extension F 2 2 with its supplied algebra structure. "
                + "The existing Extension cardinality and dimension theorems give "
                + "q=16, m=2, card(E)=256, N=255 and M=17. Choose one generator of "
                + "E units and its exponent equivalence e; R is the same trace-one "
                + "set throughout. It has 16 elements, its forbidden subgroup has "
                + "15 elements, and its ordered differences have multiplicities "
                + "16, 0 and 1 in the three cases. The relative trace of one is "
                + "zero because the characteristic is two and the relative degree "
                + "is two; surjectivity still follows from separability.")),
            Paragraph(Text("Let rho, pi and theta be reduction from ZMod 255 to "
                + "ZMod 17, ZMod 85 and ZMod 3 respectively, and let alpha reduce "
                + "ZMod 85 to ZMod 17. Then rho=alpha composed with pi. Reduction "
                + "rho is injective on R, hence pi is also injective there. The "
                + "Chinese remainder equivalence identifies ZMod 255 with "
                + "ZMod 85 x ZMod 3 by the joint map (pi,theta). For s in ZMod 85 "
                + "with alpha(s) nonzero, every joint lift of (s,t) lies off the "
                + "forbidden subgroup. Each prescribed joint difference (s,t) "
                + "has exactly one ordered R-pair, and prescribing only s gives "
                + "exactly three. Theta does not factor through pi on the full "
                + "cyclic group: 0 and 85 have the same pi-image and different "
                + "theta-images. These conclusions supply this relative difference "
                + "interface and do not construct a set of order 765 or resolve "
                + "a multiplier conjecture.")))));

    private static DocumentBlock Node(string declaration, string title, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create("cyclic-trace-one-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Statement(declaration)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Statement(string declaration)
    {
        Formula i = F.Id("i"), j = F.Id("j"), s = F.Id("s"), t = F.Id("t"),
            p = F.Id("p"), m = F.Id("M"), y = F.Id("y");
        Formula body = declaration switch
        {
            "step" => Eqn(Step, Call("NatDiv", Sub(Card(EE), F.D(1)), Sub(Card(FF), F.D(1)))),
            "cyclicSet" => All(i, Index, IffOf(Member(i, R),
                Member(Exp(i), Call("traceOne", FF, EE)))),
            "differenceFiber" => All(s, Index, Eqn(Difference(s), Subtype(p, Product(Index, Index),
                And(Member(Fst(p), R), And(Member(Snd(p), R), Eqn(Sub(Fst(p), Snd(p)), s)))))),
            "forbidden_iff" => All(i, Index, IffOf(
                Member(Call("val", Exp(i)), Call("range", Call("algebraMap", FF, EE))), Forbidden(i))),
            "card_differenceFiber" => All(s, Index,
                And(Imp(Eqn(s, F.D(0)), Eqn(Card(Difference(s)), Count(1))),
                    And(Imp(And(NotOf(Eqn(s, F.D(0))), Forbidden(s)), Eqn(Card(Difference(s)), F.D(0))),
                        Imp(NotOf(Forbidden(s)), Eqn(Card(Difference(s)), Count(2)))))),
            "step_dvd" => new Formula.Relation(Step, FormulaRelationOperator.Divides, NN),
            "reduction_injOn" => All(m, Named("Nat"), Imp(Eqn(Step, m),
                Call("InjOn", Call("reduce", NN, m), R))),
            "jointFiber" => All(s, AA, All(t, BB, Eqn(Joint(s, t), Subtype(p, Product(Index, Index),
                And(Member(Fst(p), R), And(Member(Snd(p), R),
                    Eqn(Call("apply", CC, Sub(Fst(p), Snd(p))), Pair(s, t)))))))),
            "projectionFiber" => All(s, AA, Eqn(Projection(s), Subtype(p, Product(Index, Index),
                And(Member(Fst(p), R), And(Member(Snd(p), R),
                    Eqn(Fst(Call("apply", CC, Sub(Fst(p), Snd(p)))), s)))))),
            "card_jointFiber" => All(s, AA, All(t, BB,
                Eqn(Card(Joint(s, t)), Card(Difference(Lift(s, t)))))),
            "card_projectionFiber" => All(s, AA, Imp(All(t, BB, NotOf(Forbidden(Lift(s, t)))),
                Eqn(Card(Projection(s)), Mul(Card(BB), Count(2))))),
            _ => throw new System.InvalidOperationException(declaration)
        };
        bool quotient = declaration is "jointFiber" or "projectionFiber" or "card_jointFiber" or "card_projectionFiber";
        if (quotient)
            body = All(AA, Named("Type"), All(BB, Named("Type"),
                Seq(OpenBracket, Call("AddCommGroup", AA), CloseBracket, Sp,
                    OpenBracket, Call("AddCommGroup", BB), CloseBracket, Comma, Sp,
                    All(CC, Seq(Index, Sp, Equiv, Sp, Product(AA, BB)), body))));
        if (declaration != "step")
            body = All(NN, Named("Nat"), All(EEq,
                Seq(Call("Multiplicative", Index), Sp, Equiv, Star, Sp, Call("Units", EE)), body));
        body = Seq(OpenBracket, Call("Algebra", FF, EE), CloseBracket, Comma, Sp, body);
        if (declaration != "card_jointFiber")
            body = Seq(OpenBracket, Call("Finite", EE), CloseBracket, Sp, body);
        return Disp(All(FF, Named("Type"), All(EE, Named("Type"),
            Seq(OpenBracket, Call("Field", FF), CloseBracket, Sp,
                OpenBracket, Call("Field", EE), CloseBracket, Sp, body))));
    }
    private static Formula FF => F.Id("F");
    private static Formula EE => F.Id("E");
    private static Formula NN => F.Id("N");
    private static Formula EEq => F.Id("e");
    private static Formula AA => F.Id("A");
    private static Formula BB => F.Id("B");
    private static Formula CC => F.Id("c");
    private static Formula Index => Call("ZMod", NN);
    private static Formula Step => Call("step", FF, EE);
    private static Formula R => Call("cyclicSet", FF, EE, EEq);
    private static Formula Exp(Formula i) => Call("apply", EEq, Call("ofAdd", i));
    private static Formula Difference(Formula s) => Call("differenceFiber", FF, EE, EEq, s);
    private static Formula Joint(Formula s, Formula t) => Call("jointFiber", FF, EE, EEq, CC, s, t);
    private static Formula Projection(Formula s) => Call("projectionFiber", FF, EE, EEq, CC, s);
    private static Formula Lift(Formula s, Formula t) => Call("apply", Call("symm", CC), Pair(s, t));
    private static Formula Forbidden(Formula s) => Seq(Exists, Sp, F.Id("j"), Colon, Sp, Index, Comma, Sp,
        Eqn(Mul(Call("cast", Step, Index), F.Id("j")), s));
    private static Formula Count(byte k) => new Formula.Power(Card(FF), Sub(Call("finrank", FF, EE), F.D(k)));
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
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Card(Formula x) => Call("NatCard", x);
    private static Formula Subtype(Formula x, Formula type, Formula condition) => Call("Subtype",
        Seq(Paren(Seq(x, Colon, Sp, type)), Sp, Mapsto, Sp, condition));
}
