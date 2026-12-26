using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PrimitiveRoot;

internal sealed class PrimitiveRootErdos985Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/PrimitiveRoot/Erdos985.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime primitive roots below every odd prime",
        H("Erdős #985"), Blocks(
            Describe.Lean(DescribeId.Create("erdos985-large-prime"),
                DeclarationHandle.Create(Prefix + "erdos985_large_prime"),
                H("The large-prime range"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Let p be prime and p≥5000000. For every nonprincipal complex " +
                    "Dirichlet character modulo p whose order divides the radical of p−1, " +
                    "assume its LFunction has no zero at s with Re(s)>1/2 and " +
                    "|Im(s)|≤4sqrt(p). There is a prime q<p of order p−1 modulo p.")),
                Paragraph(Text(
                    "A nonprincipal character modulo a prime has conductor p. " +
                    "DirichletTriangleBound.characterTriangle_prime_bound bounds the norm " +
                    "of the triangular sum by (165458/111375)sqrt(p)log(p)−1/p. " +
                    "Taking the absolute real part and applying " +
                    "DirichletTrianglePerron.characterTriangle_nat supplies the " +
                    "nonprincipal input to SieveThresholdUnconditional. " +
                    "PrincipalTriangleLower.principal_smoothedCharacterSum_large supplies " +
                    "the unconditional principal lower bound (23/50)p."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("erdos985-compatibility"),
                DeclarationHandle.Create(Prefix + "erdos985_of_GRH"),
                H("The finite-height implication"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Assume the preceding finite-height zero exclusion for primes " +
                    "p≥5000000. Then every prime p≠2 has a prime primitive root below p. " +
                    "SmallPrimes.FiniteRangeExtended supplies 3≤p<5000000 from literal " +
                    "certificates checked by the Lean kernel. Positive slots use Lucas " +
                    "order tests with certified prime factors; composite slots exhibit " +
                    "a nontrivial divisor. The odd-slot coverage has no omitted interval."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("erdos985"),
                DeclarationHandle.Create(Prefix + "erdos985"),
                H("Every odd prime has a smaller prime primitive root"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(
                    LibraryNoteRef.Create("D5/L/ArithUnits/mcgown2016grosswald")),
                Blocks(Paragraph(Text(
                    "McGown, Treviño and Trudgian, Theorem 1, prove on GRH that every " +
                    "prime p>2791 has a prime primitive root below sqrt(p)−2; with a " +
                    "check of the smaller odd primes this gives the same conclusion. " +
                    "The proof here uses the weaker explicit threshold p≥5000000 and " +
                    "kernel-checked certificates below it.")),
                Paragraph(Text(
                    "An earlier unconditional Lean proof is available in " +
                    "lixiang90/jsp-818-prime-primitive-roots as JSP818.erdos_985. " +
                    "The formal-conjectures project records Erdős #985 as solved in " +
                    "google-deepmind/formal-conjectures pull request 8111. " +
                    "The present argument uses the same Dirichlet GRH, explicit sieve " +
                    "and finite-certificate route; its contribution is a separate " +
                    "checked implementation of the complete theorem.")),
                Paragraph(Text(
                    "For every natural prime p other than 2, there is a natural prime q<p " +
                    "with orderOf(q : ZMod p)=p−1. The exclusion p≠2 is necessary: " +
                    "there is no prime below 2. The endpoint p=3 is attained by q=2, " +
                    "so the bound q<p cannot uniformly be replaced by q≤p−2.")),
                Paragraph(Text(
                    "The imported Zeros.GRH entry supplies " +
                    "LFunction_ne_zero_of_half_lt_re: for every nonzero modulus and " +
                    "complex Dirichlet character, Re(s)>1/2 and (χ≠1 or s≠1) imply " +
                    "χ.LFunction(s)≠0. Its proof is Levent Alpöge's, as ported in that " +
                    "module. Applying it to nonprincipal characters discharges every " +
                    "zero-exclusion premise of erdos985_of_GRH.")),
                Paragraph(Text(
                    "The large-prime sieve uses the triangular sum at x=p and extracts " +
                    "a prime in its support q<p. The finite-range checker also exports " +
                    "q<p, although its literal witnesses can be smaller. A quantitative " +
                    "bound from a shorter triangular sum would require new estimates; " +
                    "a uniform bound on the finite witnesses would require propagating " +
                    "that bound through the checker and its certificates. Neither is " +
                    "part of these interfaces. IsPrimitiveRoot(q : ZMod p)(p−1) is " +
                    "equivalent to the stated order equality by " +
                    "IsPrimitiveRoot.orderOf and IsPrimitiveRoot.eq_orderOf."))),
                DescribeRole.Theorem))));
}
