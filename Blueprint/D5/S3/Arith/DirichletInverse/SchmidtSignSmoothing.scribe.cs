using StrataLint.Engine;

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DirichletInverse;

internal sealed class SchmidtSignSmoothingDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/DirichletInverse/SchmidtSignSmoothing";
    private const string Digest =
        "Both partition transforms of the Dirichlet inverse oscillate cofinally for each Schmidt sign regime.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/schmidt2022factorization");
    private static readonly Formula N = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Z = new Formula.Integers();
    private static readonly Formula AF = Call("ArithmeticFunction", Z);
    private static readonly Formula NIndex = F.Id("n"), M = F.Id("m"), J = F.Id("j"), Q = F.Id("q");
    private static readonly Formula G = F.Id("g"), FInput = F.Id("f"), S = F.Id("S");
    private static readonly Formula Cutoff = F.Id("N"), Sign = F.Id("c"), Unit = F.Id("u");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Cofinal sign oscillation for Schmidt's partition convolutions"), Blocks(
            Paragraph(Text("Schmidt's Definitions 1.96–1.98 and Conjecture 1.99 concern the signs of two "
                + "partition convolutions of Dirichlet inverses. Clauses C.1 and C.2 use constant-sign inputs. "
                + "Clauses C.3 and C.4 use inputs taking both signs. "
                + "[Thesis, printed p. 90](https://arxiv.org/pdf/2209.12287v1#page=107) · "
                + "[Printed p. 91](https://arxiv.org/pdf/2209.12287v1#page=108)")),
            Definition("AF", "Integer-valued arithmetic functions",
                Equal(F.Id("AF"), AF),
                AssessedProvenance.FromRepo(Source),
                "Arithmetic functions have value zero at index zero and are integer-valued on the positive integers. "
                + "Their multiplication is Dirichlet convolution."),
            Definition("p1", "Distinct-part Euler product", Kernel(1),
                AssessedProvenance.FromLiterature(Source),
                "The first kernel is the coefficient of the product of the factors one plus q to the m "
                + "over positive integers m in the coefficientwise topology on integer formal power series."),
            Definition("p2", "Reciprocal Euler product", Kernel(2),
                AssessedProvenance.FromLiterature(Source),
                "Each reciprocal factor is the formal geometric sum in minus q to the m. "
                + "The difference of each factor from one starts in degree at least m, so the products "
                + "exist coefficientwise. Both constant coefficients are one."),
            Definition("s1", "First partition convolution", Transform(1),
                AssessedProvenance.FromLiterature(Source),
                "The arithmetic input is summed over positive indices up to and including n."),
            Definition("s2", "Parity-twisted partition convolution", Transform(2),
                AssessedProvenance.FromLiterature(Source),
                "The factor minus one to the n multiplies the entire second sum."),
            Definition("BothSigns", "Cofinal strict signs", BothSignsFormula(),
                AssessedProvenance.FromRepo(Source),
                "For each cutoff there is a strictly positive value and a strictly negative value, both later than the cutoff."),
            Definition("BadCutoffs", "Failed sign cutoffs", BadCutoffsFormula(),
                AssessedProvenance.FromRepo(Source),
                "A positive integer is in this set when the sequence's Int.sign fails to be constant from that index onward."),
            Definition("SourceCounterexample", "Properties shared by the two counterexamples", CounterexampleFormula(),
                AssessedProvenance.FromRepo(Source),
                "The input is normalized, completely multiplicative, nowhere zero on the positive integers, and nonconstant. "
                + "The output is the pointwise product of the input and the Möbius function. It is the Dirichlet inverse "
                + "and is inverse under convolution in both orders. Each transformed output has cofinal strict signs "
                + "and an unbounded set of failed cutoffs."),
            Describe.Lean(DescribeId.Create("schmidt-sign-counterexamples"),
                DeclarationHandle.Create(Gid + ".conjecture_1_99_counterexamples"),
                H("Two inputs refute all four clauses"),
                StatementSource.FromAuthor(Disp(And(
                    Paren(Witness(Bind(FormulaQuantifier.ForAll, "n", N,
                        Implies(Lt(D(0), NIndex), Lt(D(0), Apply(FInput, NIndex)))))),
                    Paren(Witness(Equal(Apply(FInput, D(2)), new Formula.Negate(D(1)))))))),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The first witness is positive at every positive index. The second takes opposite signs "
                        + "at one and two. Cofinal strict signs make every positive cutoff fail for both transforms of each "
                        + "witness. Thus both sets of failed cutoffs have no finite upper bound, refuting the boundedness "
                        + "required in each clause independently of the sign convention at zero.")),
                    Paragraph(Text("Definition 1.98 takes the supremum Mᵢ of the failed positive cutoffs. In C.1–C.4 the "
                        + "thesis prints sgn(f(Mᵢ[f⁻¹])) on the left of the sign equation. The right-hand sides at f(1) = 1 "
                        + "are, in order, −1, +1, +1, −1. When the input is everywhere positive and M₁ is a positive "
                        + "integer, the printed left-hand side of C.1 is positive. Definition 1.98 supplies no positive "
                        + "integer argument for an empty failed-cutoff set. The Lean endpoint concerns the absence of an "
                        + "upper bound for the failed cutoffs. It requires no evaluation of the nested sign expressions.")),
                    Paragraph(Text("Start with weight one at odd primes and weight one or minus one at two. At each stage "
                        + "choose odd primes p and q beyond the previous cutoff with p less than q. Give them a common positive "
                        + "integer weight T. The Möbius-weighted diagonal term is −T at p and T² at pq. The lower terms at p "
                        + "are unchanged. At pq each lower term with nonzero Möbius value contains at most one new prime "
                        + "factor and hence grows at most linearly in T. One sufficiently large T gives the desired signs "
                        + "at both indices for both kernels. The two odd indices reverse the signs in the second transform.")),
                    Paragraph(Text("Stages preserve all earlier weights through the preceding cutoff. The final weight "
                        + "at an index r is read at stage r. Prime factorization then gives one arithmetic function for "
                        + "each seed that preserves every earlier row. The Möbius–zeta identity and complete multiplicativity "
                        + "identify the pointwise Möbius product with the Dirichlet inverse."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("schmidt-2022-sign-smoothing-conjecture-1-99"),
                    ResolutionKind.Refuted))),
        anchors: [
            Anchor.ParseCanonical("mathlib/module/Mathlib.NumberTheory.ArithmeticFunction.Moebius"),
            Anchor.ParseCanonical("mathlib/module/Mathlib.RingTheory.PowerSeries.PiTopology"),
            Anchor.ParseCanonical("lit/schmidt2022factorization")]));

    private static DocumentBlock Definition(string name, string title, Formula formula,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create("schmidt-sign-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Gid + "." + name), H(title),
            StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))),
            DescribeRole.Definition);

    private static Formula Kernel(byte index)
    {
        var factor = Paren(Add(D(1), new Formula.Power(Q, M)));
        var product = Seq(new Formula.Subscript(Prod, LeqTo(D(1), M)), Sp,
            index == 1 ? factor : new Formula.Power(factor, new Formula.Negate(D(1))));
        return Bind(FormulaQuantifier.ForAll, "n", N,
            Equal(Apply(Subscript("p", index), NIndex),
                Seq(OpenBracket, new Formula.Power(Q, NIndex), CloseBracket, Sp, product)));
    }

    private static Formula Transform(byte index)
    {
        var term = Multiply(Apply(G, J), Apply(Subscript("p", index), Sub(NIndex, J)));
        var sum = Seq(Sum, Underscore, Grp(Equal(J, D(1))), Caret, Grp(NIndex), Sp, term);
        return Bind(FormulaQuantifier.ForAll, "g", AF, Bind(FormulaQuantifier.ForAll, "n", N,
            Equal(Apply(Subscript("s", index), G, NIndex), index == 1 ? sum :
                Multiply(new Formula.Power(Paren(new Formula.Negate(D(1))), NIndex), Paren(sum)))));
    }

    private static Formula BothSignsFormula()
    {
        var positive = Bind(FormulaQuantifier.Exists, "n", N,
            And(Lt(Cutoff, NIndex), Lt(D(0), Apply(S, NIndex))));
        var negative = Bind(FormulaQuantifier.Exists, "n", N,
            And(Lt(Cutoff, NIndex), Lt(Apply(S, NIndex), D(0))));
        return Bind(FormulaQuantifier.ForAll, "S", Seq(N, Sp, To, Sp, Z),
            Iff(Call("BothSigns", S), Paren(Bind(FormulaQuantifier.ForAll, "N", N,
                And(Paren(positive), Paren(negative))))));
    }

    private static Formula BadCutoffsFormula()
    {
        var constantSign = Bind(FormulaQuantifier.Exists, "c", Z,
            Bind(FormulaQuantifier.ForAll, "n", N, Implies(LeqTo(Cutoff, NIndex),
                Equal(Call("sign", Apply(S, NIndex)), Sign))));
        var predicate = And(LeqTo(D(1), Cutoff), new Formula.Not(Paren(constantSign)));
        var set = Seq(OpenBrace, Cutoff, Sp, InMacro, Sp, N, Sp, Mid, Sp, predicate, CloseBrace);
        return Bind(FormulaQuantifier.ForAll, "S", Seq(N, Sp, To, Sp, Z), Equal(Call("BadCutoffs", S), set));
    }

    private static Formula CounterexampleFormula()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var mul = Bind(FormulaQuantifier.ForAll, "a", N, Bind(FormulaQuantifier.ForAll, "b", N,
            Equal(Apply(FInput, Multiply(a, b)), Multiply(Apply(FInput, a), Apply(FInput, b)))));
        var nonzero = Bind(FormulaQuantifier.ForAll, "n", N,
            Implies(Lt(D(0), NIndex), Ne(Apply(FInput, NIndex), D(0))));
        var nonconstant = Bind(FormulaQuantifier.Exists, "n", N,
            And(Lt(D(0), NIndex), Ne(Apply(FInput, NIndex), Apply(FInput, D(1)))));
        var inverse = Bind(FormulaQuantifier.Exists, "u", Call("Invertible", Apply(FInput, D(1))),
            Equal(G, Call("dirichletInverse", FInput, Unit)));
        var first = Apply(Subscript("s", 1), G);
        var second = Apply(Subscript("s", 2), G);
        Formula[] clauses = [
            Equal(Apply(FInput, D(1)), D(1)), Paren(mul), Paren(nonzero), Paren(nonconstant),
            Equal(G, Call("pmul", Mu, FInput)), Paren(inverse),
            Equal(Seq(FInput, Sp, Star, Sp, G), D(1)), Equal(Seq(G, Sp, Star, Sp, FInput), D(1)),
            Call("BothSigns", first), Call("BothSigns", second),
            new Formula.Not(Call("BddAbove", Call("BadCutoffs", first))),
            new Formula.Not(Call("BddAbove", Call("BadCutoffs", second)))
        ];
        var conjunction = Seq(clauses.SelectMany((clause, index) =>
            index == 0 ? new[] { clause } : new[] { Sp, Land, Sp, clause }).ToArray());
        return Bind(FormulaQuantifier.ForAll, "f", AF, Bind(FormulaQuantifier.ForAll, "g", AF,
            Iff(Call("SourceCounterexample", FInput, G), Paren(conjunction))));
    }

    private static Formula Witness(Formula regime) =>
        Bind(FormulaQuantifier.Exists, "f", AF, Bind(FormulaQuantifier.Exists, "g", AF,
            And(Call("SourceCounterexample", FInput, G), Paren(regime))));

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula Apply(Formula name, params Formula[] args) => new Formula.Apply(name, [.. args]);
    private static Formula Call(string name, params Formula[] args) =>
        Apply(Seq(Operatorname, Grp(F.Id(name))), args);
    private static Formula Subscript(string name, byte index) => new Formula.Subscript(F.Id(name), D(index));
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula And(Formula l, Formula r) => new Formula.Logic(l, FormulaLogicOperator.And, r);
    private static Formula Iff(Formula l, Formula r) => new Formula.Logic(l, FormulaLogicOperator.Iff, r);
    private static Formula Implies(Formula l, Formula r) => new Formula.Logic(l, FormulaLogicOperator.Implies, r);
    private static Formula Lt(Formula l, Formula r) => new Formula.Relation(l, FormulaRelationOperator.LessThan, r);
    private static Formula LeqTo(Formula l, Formula r) =>
        new Formula.Relation(l, FormulaRelationOperator.LessThanOrEqual, r);
    private static Formula Ne(Formula l, Formula r) => new Formula.Relation(l, FormulaRelationOperator.NotEqual, r);
    private static Formula Sub(Formula l, Formula r) => new Formula.Binary(l, FormulaBinaryOperator.Subtract, r);
}
