using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra;

internal sealed class CyclicBarClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/HomologicalAlgebra/CyclicBarClassification.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The existing cyclic bar readout classifies actual finite cyclic third cohomology by n-torsion.",
        H("Finite cyclic third cohomology and the cyclic bar readout"),
        Blocks(
            Paragraph(Text("Let G be a group and M an arbitrary additive commutative group " +
                "with trivial G-action. Fix a nonzero natural number n, an element g of G, " +
                "hg asserting that every element belongs to Subgroup.zpowers g, and " +
                "hn : Nat.card G = n. Write H3(G,M) for Mathlib's " +
                "groupCohomology (Rep.trivial ℤ G M) 3, and M[n] for " +
                "AddSubgroup.torsionBy M (n : ℤ), whose elements satisfy n times v = 0. " +
                "The hypotheses include n = 1.")),
            Paragraph(Text("Use the unnormalized inhomogeneous bar convention " +
                "dB(a,b,c) = B(b,c) - B(ab,c) + B(a,bc) - B(a,b). " +
                "The existing CyclicBarNaturality.cyclicH3Readout(g,n) evaluates a " +
                "cocycle class by E(f,g,n) = sum of f(g,g raised to j,g) for 0 <= j < n. " +
                "Its period proof g raised to n = 1 is obtained from hn. " +
                "Degenerate bar terms are retained, and representatives need not be normalized.")),
            Node("cyclic-bar-classification-injective", "cyclicH3Readout_injective",
                "Injectivity from a finite-prefix primitive",
                "Under these hypotheses, the existing cyclicH3Readout from H3(G,M) to M " +
                "is injective. In particular, a cocycle with zero cyclic evaluation " +
                "represents the zero class in Mathlib's actual third cohomology.",
                "Choose the bounded exponent index(b) with g raised to index(b) = b " +
                "and 0 <= index(b) < n using the specified-generator equivalence. " +
                "For an arbitrary three-cocycle f set N(a,b) = f(1,1,b) - f(a,1,1) " +
                "and F = f - dN. The cocycle equation makes F normalized, and " +
                "unnormalized bar telescoping shows E(F,g,n) = E(f,g,n). " +
                "For any three-cocycle, its complete row R(a) = sum of f(a,g raised to j,g) " +
                "for j < n is additive in a, by summing the five-term cocycle equation. " +
                "Consequently zero evaluation at g kills all rows of F. " +
                "Put P(a,b) = sum of F(a,g raised to j,g) for 0 <= j < index(b). " +
                "The prefix recurrence has a wrap defect equal to a complete row; " +
                "zero rows remove it. This gives dP = F on the generator slice. " +
                "The residual cocycle F - dP vanishes when its last argument is one " +
                "or g, and induction along powers of g makes it zero everywhere. " +
                "Thus B = N + P satisfies dB = f pointwise. The wrap argument also " +
                "covers n = 1 without assuming index(g) = 1. " +
                "The comparison comp_d₂₃_eq and cochainsIso₂/cochainsIso₃ identify " +
                "B with a preimage under Mathlib's incoming differential. " +
                "The toCycles_i and toCycles_comp_homologyπ identities then kill " +
                "the actual class. Applying this to the difference of two classes proves injectivity."),
            Node("cyclic-bar-classification-torsion", "cyclicH3EquivTorsion",
                "Additive equivalence with the n-torsion subgroup",
                "cyclicH3EquivTorsion(g,hg,hn) is an additive equivalence " +
                "H3(G,M) ≃+ M[n]. Its forward map is the existing cyclicH3Readout " +
                "with codomain restricted to M[n].",
                "For a cocycle, row additivity gives R(g raised to n) = n times R(g). " +
                "Since g raised to n = 1 and R(1) = 0, every class readout is killed " +
                "by n. For n > 1, the existing cyclicH3Readout_realizes_torsion " +
                "supplies the carry class, pulled back along the specified-generator " +
                "isomorphism to the multiplicative form of ZMod n, with multiplier one. " +
                "This realizes every element of M[n]. For n = 1, the only such " +
                "element is zero and the zero class realizes it. " +
                "AddEquiv.ofBijective combines this surjectivity with the injectivity " +
                "above. The equivalence inverse uses choice; the boundary primitive " +
                "in the injectivity argument is the explicit finite sum just displayed.",
                DescribeRole.Definition),
            Node("cyclic-bar-classification-apply", "cyclicH3EquivTorsion_apply",
                "The forward map computes to the existing readout",
                "For every c in H3(G,M), coercing cyclicH3EquivTorsion(g,hg,hn)(c) " +
                "from M[n] to M gives cyclicH3Readout g n " +
                "(hn ▸ (pow_card_eq_one' (x := g))) c.",
                "This simp theorem is a definitional equality. On a cocycle class " +
                "the existing cyclicH3Readout_π equation therefore computes the " +
                "forward value as the same unnormalized bar sum E(f,g,n)."))));

    private static DocumentBlock Node(string id, string declaration, string title,
        string statement, string proof, DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), role);
}
