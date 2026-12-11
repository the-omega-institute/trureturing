using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class RationalSedentarinessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/RationalSedentariness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational criterion for integral circulant sedentariness",
        H("A rational criterion for integral circulant sedentariness"),
        Blocks(
            Describe.Lean(DescribeId.Create("maskgraph"), DeclarationHandle.Create(Prefix + "maskGraph"),
                H("maskGraph"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct residues modulo n are adjacent when the gcd of n with the representative of either oriented difference belongs to D."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("leasteigenvalue"), DeclarationHandle.Create(Prefix + "leastEigenvalue"),
                H("leastEigenvalue"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive order, the common exponent shift uses the least eigenvalue over all positive divisors g of n."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("necklace"), DeclarationHandle.Create(Prefix + "necklace"),
                H("necklace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The eigenvalue at gcd class g is the sum over d in D of the integer Ramanujan sums c(n/d,g) from DivisorGrid. The rational necklace sums one monomial for each divisor g of positive n. Its coefficient is φ(n/g) and its exponent is the eigenvalue at g minus the least eigenvalue, taken in the natural numbers. At 1 the polynomial evaluates to n."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("amplitude-norm-eq-necklace"), DeclarationHandle.Create(Prefix + "amplitude_norm_eq_necklace"),
                H("amplitude norm eq necklace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each positive n, D contained in the proper divisors of n, vertex u and real time t, the return norm at u equals the complex modulus of the necklace evaluated at exp(it), divided by n. The integer eigenvalues supply the common phase from the exponent shift. Each Fourier frequency contributes weight 1/n and each gcd class has φ(n/g) frequencies."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sedentary-iff-rational-sturm"), DeclarationHandle.Create(Prefix + "sedentary_iff_rational_sturm"),
                H("sedentary iff rational sturm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each positive n, D contained in the proper divisors of n, and vertex u, the return norm is bounded below by a positive constant at every positive time exactly when the necklace is nonzero at -1 and the rational Sturm chain for its half-angle norm polynomial H and H derivative has equal leading-sign variations at both infinities. The sampled phase reaches the entire unit circle at positive times and the continuous necklace modulus attains its minimum there. This recovers the necklace criterion of Meagher, Monterde and Nguyen, Sedentariness in Cayley graphs, arXiv:2611.00567v1, Theorem 5.7, for the proper-divisor masks in their §9 question."))), DescribeRole.Theorem),
            Paragraph(Text("For the empty graph on six vertices, the necklace is the constant 6 and both variations are zero. For K₂, the mask is {1} at order 2. The necklace 1 + X² vanishes at i and -i, with variations 2 and 0 at negative and positive infinity. For C₆, the same mask at order 6 gives 1 + 2X + 2X³ + X⁴ and variations 3 and 1. Neither graph is sedentary.")),
            Paragraph(Text("For the unitary Cayley graph G₁₂ in Remark 5.10, the mask {1} gives the jumps 1, 5, 7 and 11 modulo 12. The necklace 1 + 2X² + 6X⁴ + 2X⁶ + X⁸ takes the value 12 at -1 and both variations are 4, so the graph is sedentary."))), []));
}
