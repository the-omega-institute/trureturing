using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes;

internal sealed class DeFrancoTwinPrimeAnalogueDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Arith/Primes/DeFrancoTwinPrimeAnalogue.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PrimeForms/defranco2026on");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each DeFranco sieve interval contains a twin-prime analogue, and its prime indicator equals true.",
        H("Twin-prime analogues in every DeFranco sieve interval"),
        Blocks(
            Definition("admissible", "Admissible", "Admissible seed lists",
                "Section 5.2 starts with m integers kⱼ greater than 1 and m at least 2. "
                + "Each kⱼ is represented as a natural number. The list preserves repetitions for the product, "
                + "and its finite set S₁ is used for set difference and divisibility. The sieve starts at i = 1."),
            Definition("multiple", "PositiveMultiple", "Positive multiples",
                "The paper's ℕS consists of integers c·k with k in S and integer c at least 1. "
                + "A zero or negative integer is outside this set whenever the members of S are positive."),
            Definition("modulus", "M", "The sieve moduli",
                "The initial values are M₀ = 1 and M₁ = ∏ⱼ kⱼ. For each i at least 1 the next modulus is "
                + "Mᵢ times the product of the elements of the finite set Bᵢ. Each survivor contributes one factor."),
            Paragraph(Text(
                "A₁ is the integer interval [1,M₁] with S₁ removed. The next candidate set consists of "
                + "b + rMᵢ for every b in Bᵢ and integer 0 ≤ r < Mᵢ₊₁/Mᵢ. "
                + "These nonnegative translation indices can be represented as naturals. The defining product makes the quotient exact.")),
            Paragraph(Text(
                "B₁ is A₁ with the positive multiples of S₁ removed. For i at least 1, "
                + "Bᵢ₊₁ is Aᵢ₊₁ with the positive multiples of Bᵢ ∖ {1} removed. "
                + "All candidates are positive, so natural divisibility implements removal of positive multiples.")),
            Definition("witness", "Witness", "The signed witness conditions",
                "The positive integers r, t₁ and t₂ satisfy p = rM₁ − t₁, q = rM₁ + t₂ and t₂ − t₁ < M₁. "
                + "Both t₂ and M₁ − t₁ must be outside ℕS₁. The conditions allow M₁ − t₁ to be nonpositive. "
                + "All subtractions in these clauses are in the integers."),
            Definition("prime-pair", "TwinPrimeAnalogue", "Twin-prime analogues",
                "At the chosen stage i, both numbers must be prime, p must belong to Aᵢ ∪ Aᵢ₊₁, "
                + "q must belong to Aᵢ₊₁, and the pair must admit the signed witness. "
                + "The source defines interval membership by the second coordinate q."),
            Describe.Lean(
                DescribeId.Create("defranco-interior-pair"),
                DeclarationHandle.Create(Owner + "InteriorAnalogue"),
                H("An analogue with both primes surviving in the strict interior"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The strengthened predicate also requires p and q in Bᵢ₊₁ and Mᵢ < p < q < Mᵢ₊₁."))),
                DescribeRole.Definition),
            Definition("indicator", "primeIndicator", "The Boolean prime indicator",
                "This Boolean implements the paper’s convention that interval membership is determined by "
                + "the second coordinate. It is true when p and q form a twin-prime analogue, both survive "
                + "in Bᵢ₊₁, and q lies in the closed interval [Mᵢ,Mᵢ₊₁]. The theorem places both primes "
                + "strictly inside the interval, so the indicator is also true if interval membership is required for both primes. "
                + "The paper also describes a nonprime pair indicator and an individual-prime test. "
                + "Dropping primality from the same witnesses also gives the nonprime pair indicator. "
                + "The individual-prime test takes a different kind of input."),
            Describe.Lean(
                DescribeId.Create("defranco-twin-prime-analogue-result"),
                DeclarationHandle.Create(Owner + "exists_twin_prime_analogue"),
                H("The prime indicator is true for every admissible seed list and stage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The proof inducts on the sieve stage to show that each positive representative at "
                        + "most Mᵢ and coprime to Mᵢ survives. At a successor, use the positive representative "
                        + "(x−1) mod Mᵢ + 1. Every excluded factor divides the new modulus, and the representative "
                        + "gives a translation in the required range.")),
                    Paragraph(Text(
                        "Since Mᵢ−1 survives, Mᵢ₊₁ is at least Mᵢ(Mᵢ−1). When Mᵢ is at least 5, "
                        + "two applications of Bertrand’s postulate give Mᵢ < p < 2Mᵢ < q < 4Mᵢ ≤ Mᵢ₊₁. "
                        + "The pinned Bertrand bound is weak at the upper endpoint. Equality is excluded since "
                        + "twice an integer greater than 1 is composite. All factors of Mᵢ₊₁ in its defining "
                        + "product are at most Mᵢ, so both primes are coprime to Mᵢ₊₁ and survive.")),
                    Paragraph(Text(
                        "The multiple 2Mᵢ of M₁ lies between the two primes. With r = ⌊q/M₁⌋, "
                        + "rM₁ is at least 2Mᵢ and strictly below q because the prime q exceeds M₁. "
                        + "The offsets are positive and t₂ < M₁ gives t₂ − t₁ < M₁. "
                        + "Modulo each seed, t₂ agrees with q and M₁ − t₁ agrees with p. Each seed is a "
                        + "proper positive integer less than either prime and cannot divide that prime.")),
                    Paragraph(Text(
                        "Modulus four occurs at the first stage with the list [2,2]. The survivors are "
                        + "{1,3}, M₂ = 12, and the pair (5,11) has witness (r,t₁,t₂) = (2,3,3). "
                        + "The two strict-interior survivors give the closed-interval Boolean conclusion."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("defranco-2026-twin-prime-analogue"), ResolutionKind.Proved)),
            Paragraph(Text(
                "Under the displayed conditions, the special-case sentence about ordinary twin primes fails. "
                + "For seeds [2,3], M₁ = 6, B₁ = {1,5}, and M₂ = 30. The primes 7 and 17 both occur "
                + "in B₂. Taking r = 2 and t₁ = t₂ = 5 gives offset expressions 5 and 1, neither a "
                + "positive multiple of 2 or 3. The resulting gap is 10. The proof uses the displayed definition "
                + "and the original sieve. The additional prime-only sieving step suggested at the end of "
                + "the section is a separate construction.")))));

    private static DocumentBlock Definition(
        string id, string member, string title, string commentary) =>
        Describe.Lean(
            DescribeId.Create("defranco-" + id),
            DeclarationHandle.Create(Owner + member),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(commentary))), DescribeRole.Definition);
}
