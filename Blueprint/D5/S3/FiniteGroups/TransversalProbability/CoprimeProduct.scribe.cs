using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.TransversalProbability;

internal sealed class CoprimeProductDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/FiniteGroups/TransversalProbability/CoprimeProduct.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGroups/aivazidis2023commontransversal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coprime-order assertion in ALM Problem 5.3, formalizing Ma–Zhang's proof.",
        H("Common transversal probability of coprime direct products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coprime-transversal-minimum"),
                DeclarationHandle.Create(Owner + "tp"),
                H("The finite-group minimum"),
                StatementSource.FromAuthor(Disp(Minimum())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For every finite group G, tp G is the minimum of P over the finite nonempty "
                    + "set of all subgroups of G, including the trivial subgroup and G itself. "
                    + "The implementation uses Finset.univ.inf' with the original specified-subgroup "
                    + "probability TransversalProbabilityMonotone.P. Its numerator counts actual "
                    + "common transversal subsets and its denominator is the subgroup order "
                    + "raised to its index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("coprime-transversal-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The coprime-order clause"),
                StatementSource.FromAuthor(Disp(Eq(F.Id("claim"), ClaimBody()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 5.3, arXiv:2209.00986v2, printed p. 37, asks for equality in "
                    + "(4.13), in particular when the finite group orders are coprime. "
                    + "The displayed proposition retains every such pair of actual finite groups, "
                    + "including groups of order one. NatCard denotes Nat.card, and Coprime denotes Nat.Coprime. The general equality classification remains open here."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("coprime-transversal-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("The exact product equality"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The proof is due to Haobo Ma and Wenlin Zhang, research note "
                        + "Normal-extension monotonicity: Problem 5.2 of Aivazidis, Loukaki and Müller, "
                        + "Section 4, Corollary 7, source SHA-256 "
                        + "9018aa41822dc655bc91fea965ddbdbd66532ebc217166d7fb5642a9c0361c11. "
                        + "The formalization concerns the existing preregistration #28636.")),
                    Paragraph(Text(
                        "On an s by t grid, choose independent permutations of the t columns in each "
                        + "row, then independent permutations of the s rows in each column. "
                        + "The second coordinate of the composite recovers every row permutation. "
                        + "Surjectivity of each row permutation then recovers every column permutation. "
                        + "Counting this injection proves (t!)^s (s!)^t ≤ (st)!, which gives "
                        + "orbitWeight(st) ≥ orbitWeight(s)^t orbitWeight(t)^s.")),
                    Paragraph(Text(
                        "The double coset of a pair for A × B is determined exactly by its two "
                        + "coordinate double cosets. The Mathlib quotient product equivalence restricts "
                        + "to a product of the corresponding left-coset fibres, so the component sizes "
                        + "multiply. The original TransversalProbabilityMonotone.probability_eq_orbit_product "
                        + "and sum_component_size give the literal product formula and the rectangular "
                        + "bound P(A × B) ≥ P(A)^[K:B] P(B)^[G:A].")),
                    Paragraph(Text(
                        "A trivial subgroup has all component sizes one, with orbitWeight(1)=1. "
                        + "The exact product formula yields P(A × 1)=P(A)^|K| and "
                        + "P(1 × B)=P(B)^|G|. Minimizing subgroups in the two factors give the two upper bounds. "
                        + "For nontrivial A and B, twice each index is at most the corresponding group order. "
                        + "Each probability lies in [0,1]. Both squared factors of the rectangular bound "
                        + "are therefore at least the minimum of the two axis values. Multiplication and "
                        + "order reflection through squaring give the lower bound, using natural exponents "
                        + "throughout. The trivial-coordinate cases use the exact axis identities.")),
                    Paragraph(Text(
                        "SubgroupConjugacyRatio.subgroupProductEquiv supplies the coprime subgroup "
                        + "splitting, so every subgroup of G × K satisfies the lower bound. Taking the "
                        + "attained minimum yields the displayed equality. The earlier ALM Problem 5.2 "
                        + "normal-extension inequality and Problem 5.6 factorial-product counterexample "
                        + "are available in TransversalProbabilityMonotone and FactorialProductNonunique."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alm2024-coprime-transversal-probability"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] xs) =>
        new Formula.Apply(F.Id(name), [.. xs]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Instances(Formula g, Formula body) =>
        Seq(OpenBracket, Call("Group", g), CloseBracket, Sp,
            OpenBracket, Call("Finite", g), CloseBracket, Sp, body);

    private static Formula Minimum()
    {
        var g = F.Id("G");
        var a = F.Id("A");
        var minimum = Seq(new Formula.Subscript(Min, Seq(a, Colon, Sp, Call("Subgroup", g))),
            Sp, Call("P", a));
        return All("G", F.Id("Type"), Instances(g, Eq(Call("tp", g), minimum)));
    }

    private static Formula ClaimBody()
    {
        var g = F.Id("G");
        var k = F.Id("K");
        var product = Seq(g, Sp, Times, Sp, k);
        var orderG = Call("NatCard", g);
        var orderK = Call("NatCard", k);
        var equality = Eq(Call("tp", product), Call("min",
            new Formula.Power(Call("tp", g), orderK),
            new Formula.Power(Call("tp", k), orderG)));
        return All("G", F.Id("Type"), All("K", F.Id("Type"),
            Instances(g, Instances(k,
                new Formula.Logic(Call("Coprime", orderG, orderK),
                    FormulaLogicOperator.Implies, equality)))));
    }
}
