using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Divisors;

internal sealed class DimitrovLowerBoundsC4C5Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Divisors/DimitrovLowerBoundsC4C5.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ArithUnits/dimitrov2026c4c5");
    private static readonly LibraryNoteRef ReciprocalBoundSource =
        LibraryNoteRef.Create("D5/L/ArithUnits/mazur2026reciprocal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dimitrov's reciprocal-product Conjectures 4 and 5 hold for every n ≥ 2 and k ≥ 1.",
        H("Dimitrov's full reciprocal-product lower bounds"),
        Blocks(
            Node("ordered_reciprocal_bound", "Ordered reciprocal-product bound", ReciprocalBody(),
                "For positive X≤Y≤Z and 1≤R≤Y/X, transitivity gives R≤Z/X. "
                + "The ordered statement specializes FrontierMathLean.three_term_ratio_inequality at "
                + "A=X, B=Y, C=Z, r=R. Its proof uses the modified Apache-2.0 port of that theorem "
                + "and its normalized_three_variable_inequality and add_inv_mono_on_one suppliers "
                + "by Michael Mazur, with the upstream Codex contribution disclosed in the source note.",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(ReciprocalBoundSource)),
            Node("psi_ge", "Dedekind psi exceeds n", PsiLowerBody(),
                "For every n ≥ 2, the prime-factor product gives n+1 ≤ psi(n).",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("sigma_ge_psi", "The divisor sum dominates Dedekind psi", SigmaLowerBody(),
                "Each prime-power divisor sum dominates the corresponding Dedekind factor.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("mixed_bound", "Mixed-power ordering and ratio bound", MixedBody(),
                "For positive ordered a ≤ b ≤ c, exponent m ≥ 1 and 1 ≤ q ≤ b/a, the three mixed-power terms are ordered. "
                + "The second-to-first ratio is at least q^(m−1)(1+q)/2. This same estimate applies to the reciprocal-product and Nesbitt expressions.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source)),
            Node("claim4", "Dimitrov Conjecture 4", Claim4Body(),
                "The source is arXiv:2606.12484v1, §2, PDF page 4. The variables are integers n ≥ 2 and k ≥ 1. "
                + "Nat.totient is Euler's φ, psi is the local Dedekind ψ definition, and ArithmeticFunction.sigma 1 is the positive-divisor sum. "
                + "Every exponent k is a pointwise power of a function value, and all three displayed reciprocal denominators are retained.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("claim5", "Dimitrov Conjecture 5", Claim5Body(),
                "The source's fifth conjecture uses the pointwise k-th powers in every mixed sum and denominator. "
                + "Its quantifiers and native function meanings are unchanged from Conjecture 4.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source)),
            Node("result4", "The complete Conjecture 4 inequality", Claim4Body(),
                "The native ordering 0 < φ(n) ≤ n−1 < n+1 ≤ ψ(n) ≤ σ(n) and the ordered reciprocal-product ratio lemma "
                + "give the exact ratio n(n+1)^(k−1)/(n−1)^k. Mixed-power ordering supplies the required lower ratio, "
                + "and exact field normalization produces every source numerator and denominator term. "
                + "The analytic supplier is a modified Apache-2.0 source port from pro20541/dimitrov-conjectures-lean at "
                + "95809b59deefd8dfad81e398250aedd7e1aea3b3: FrontierMathLean.add_inv_mono_on_one → "
                + "normalized_three_variable_inequality → three_term_ratio_inequality. The first is h_mono here; "
                + "the latter two are local proofs inside ordered_reciprocal_bound. Michael Mazur is the upstream author/maintainer, "
                + "with substantive OpenAI Codex generation disclosed under his direction. Local names/visibility, proof packaging "
                + "and reciprocal notation are adapted; the source note supplies immutable URLs, hashes, the complete license location "
                + "and the receiver-pin retirement condition. No new mathematical content is claimed for this port.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("dimitrov-2606-12484-conjecture-4"), ResolutionKind.Proved)),
            Node("result5", "The complete Conjecture 5 inequality", Claim5Body(),
                "Apply the same ordered bound to φ(n)^k, ψ(n)^k and σ(n)^k. With q=((n+1)/(n−1))^k, "
                + "the bound becomes (q²+7q+10)/(q+1); clearing the positive denominator and using (n²−1)^k "
                + "is exactly the displayed source right-hand side. The analytic step uses the same modified Apache-2.0 "
                + "add_inv_mono_on_one → normalized_three_variable_inequality → three_term_ratio_inequality source port described above.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("dimitrov-2606-12484-conjecture-5"), ResolutionKind.Proved))
        )));

    private static DocumentBlock Node(string name, string title, Formula formula, string prose,
        DescribeRole role, AssessedProvenance provenance, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("dimitrov-c4-c5-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static Formula ReciprocalBody()
    {
        Formula x = F.Id("X"), y = F.Id("Y"), z = F.Id("Z"), r = F.Id("R");
        Formula lhs = Mul(Parenthesized(Add(Add(x, y), z)),
            Parenthesized(Add(Add(Div(D(1), x), Div(D(1), y)), Div(D(1), z))));
        Formula rhs = Add(D(5), Mul(D(2), Parenthesized(Add(r, Div(D(1), r)))));
        Formula body = Imp(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, x),
            Imp(Le(x, y), Imp(Le(y, z), Imp(Le(D(1), r), Imp(Le(r, Div(y, x)), Ge(lhs, rhs))))));
        return All("X", Reals(), All("Y", Reals(), All("Z", Reals(), All("R", Reals(), body))));
    }

    private static Formula PsiLowerBody()
    {
        Formula n = F.Id("n");
        return All("n", Naturals(), Imp(Le(D(2), n), Le(Add(n, D(1)), Call(Named("psi"), n))));
    }

    private static Formula SigmaLowerBody()
    {
        Formula n = F.Id("n");
        return All("n", Naturals(), Imp(Le(D(2), n),
            Le(Call(Named("psi"), n), Call(Q("ArithmeticFunction", "sigma"), D(1), n))));
    }

    private static Formula MixedBody()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), q = F.Id("q"), m = F.Id("m");
        Formula A = Mul(Pow(a, m), Add(b, c));
        Formula B = Mul(Pow(b, m), Add(a, c));
        Formula C = Mul(Pow(c, m), Add(a, b));
        Formula conclusion = And(Le(A, B), And(Le(B, C), Le(Div(Mul(Pow(q, Sub(m, D(1))), Add(D(1), q)), D(2)), Div(B, A))));
        Formula body = Imp(new Formula.Relation(D(0), FormulaRelationOperator.LessThan, a),
            Imp(Le(a, b), Imp(Le(b, c), Imp(Le(D(1), m), Imp(Le(D(1), q), Imp(Le(q, Div(b, a)), conclusion))))));
        return All("a", Reals(), All("b", Reals(), All("c", Reals(), All("q", Reals(), All("m", Naturals(), body)))));
    }

    private static Formula And(Formula left, Formula right) => new Formula.Logic(Parenthesized(left), FormulaLogicOperator.And, Parenthesized(right));

    private static Formula Claim4Body()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        return All("n", Naturals(), Imp(Le(D(2), n),
            All("k", Naturals(), Imp(Le(D(1), k), Inequality4(n, k)))));
    }

    private static Formula Claim5Body()
    {
        Formula n = F.Id("n");
        Formula k = F.Id("k");
        return All("n", Naturals(), Imp(Le(D(2), n),
            All("k", Naturals(), Imp(Le(D(1), k), Inequality5(n, k)))));
    }

    private static Formula Inequality4(Formula n, Formula k)
    {
        Formula phi = Phi(n);
        Formula psi = Psi(n);
        Formula sigma = Sigma(n);
        Formula a = Mul(Pow(phi, k), Add(psi, sigma));
        Formula b = Mul(Pow(psi, k), Add(Phi(n), Sigma(n)));
        Formula c = Mul(Pow(Sigma(n), k), Add(Phi(n), Psi(n)));
        Formula lhs = Mul(Add(Add(a, b), c), Add(Add(Div(D(1), a), Div(D(1), b)), Div(D(1), c)));
        Formula nm1 = Sub(CastNat(n), D(1));
        Formula np1 = Add(CastNat(n), D(1));
        Formula denominator = Mul(Mul(CastNat(n), Pow(np1, Sub(k, D(1)))), Pow(nm1, k));
        Formula numerator = Add(Add(Mul(Mul(D(5), CastNat(n)), Mul(Pow(np1, Sub(k, D(1))), Pow(nm1, k))),
            Mul(D(2), Pow(nm1, Mul(D(2), k)))),
            Mul(Mul(D(2), Pow(CastNat(n), D(2))), Pow(np1, Sub(Mul(D(2), k), D(2)))));
        return Ge(lhs, Div(numerator, denominator));
    }

    private static Formula Inequality5(Formula n, Formula k)
    {
        Formula phi = Phi(n);
        Formula psi = Psi(n);
        Formula sigma = Sigma(n);
        Formula a = Mul(Pow(phi, k), Add(Pow(psi, k), Pow(sigma, k)));
        Formula b = Mul(Pow(psi, k), Add(Pow(Phi(n), k), Pow(Sigma(n), k)));
        Formula c = Mul(Pow(Sigma(n), k), Add(Pow(Phi(n), k), Pow(Psi(n), k)));
        Formula lhs = Mul(Add(Add(a, b), c), Add(Add(Div(D(1), a), Div(D(1), b)), Div(D(1), c)));
        Formula nm1 = Sub(CastNat(n), D(1));
        Formula n2m1 = Sub(Pow(CastNat(n), D(2)), D(1));
        Formula np1 = Add(CastNat(n), D(1));
        Formula denominator = Add(Pow(nm1, Mul(D(2), k)), Pow(n2m1, k));
        Formula numerator = Add(Add(Mul(new Formula.Number(10), Pow(nm1, Mul(D(2), k))),
            Mul(D(7), Pow(n2m1, k))), Pow(np1, Mul(D(2), k)));
        return Ge(lhs, Div(numerator, denominator));
    }

    private static Formula Phi(Formula n) => Cast(Call(Q("Nat", "totient"), n));
    private static Formula Psi(Formula n) => Cast(Call(Named("psi"), n));
    private static Formula Sigma(Formula n) => Cast(Call(Q("ArithmeticFunction", "sigma"), D(1), n));
    private static Formula CastNat(Formula n) => Cast(n);
    private static Formula Cast(Formula value) => Parenthesized(Seq(value, Colon, Sp, Reals()));
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(Parenthesized(value), exponent);
    private static Formula Div(Formula numerator, Formula denominator) => new Formula.Fraction(numerator, denominator);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Sub(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Mul(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Le(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Ge(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.GreaterThanOrEqual, right);
    private static Formula Imp(Formula left, Formula right) => new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Q(string owner, string name) => Seq(Named(owner), Dot, Named(name));
    private static Formula Call(Formula function, params Formula[] args) => new Formula.Apply(function, [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals() => Seq(Mathbb, Grp(F.Id("R")));
}
