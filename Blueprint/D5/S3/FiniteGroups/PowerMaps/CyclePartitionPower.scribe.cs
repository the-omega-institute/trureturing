using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.PowerMaps;

internal sealed class CyclePartitionPowerDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A positive power splits each cycle by a greatest common divisor. Full cycle partitions also determine centralizer orders and permutation fiber sizes.",
        H("Powers and fibers of full cycle partitions"),
        Blocks(
            Definition("gcdCycleParts", "The parts produced from one length",
                "For natural d and l in that order, this multiset of natural numbers contains gcd(l,d) "
                + "copies of l / gcd(l,d), using natural division."),
            Definition("gcdPowerPartition", "Apply the splitting rule to a partition",
                "For p in Nat.Partition n and any natural d, this gives a Nat.Partition n by binding "
                + "p.parts with gcdCycleParts d. Each replacement of a positive part has positive "
                + "sizes and preserves its sum."),
            Theorem("cycleParts_pow_on_support", "Cycle splitting on the original support",
                "Let g permute a Fintype α with DecidableEq and let d be a positive natural. Add to "
                + "(gᵈ).cycleType one singleton part for each point of g.support that becomes fixed under gᵈ. "
                + "The count of those parts is g.support.card − (gᵈ).support.card in ℕ. The resulting multiset "
                + "equals g.cycleType bound with gcdCycleParts d. The single-cycle calculation gives the "
                + "powered length l / gcd(l,d), and disjoint cycle induction combines the multisets."),
            Theorem("parts_partition_pow", "Cycle splitting with all singleton parts included",
                "For a permutation g of a Fintype α with DecidableEq and a positive natural d, "
                + "(gᵈ).partition.parts equals g.partition.parts bound with gcdCycleParts d. Points "
                + "already fixed by g contribute one part of size one each on both sides."),
            Definition("finPartition", "The full cycle partition on Fin n",
                "For a permutation g of Fin n, this is a Nat.Partition n with the same multiset of "
                + "parts as g.partition, including all singleton parts. Its index uses Fintype.card_fin."),
            Theorem("finPartition_eq_iff", "The two partition indices give the same equality test",
                "For permutations g and h of Fin n, finPartition g equals finPartition h if and only if "
                + "g.partition equals h.partition. Both equalities are determined by the parts multisets."),
            Definition("centralizerFactor", "The centralizer factor of a full partition",
                "For p in Nat.Partition n, filter its parts to the multiset s of lengths at least two. "
                + "The natural result is the factorial of n − s.sum times s.prod times the product of "
                + "(s.count j).factorial over j in s.toFinset. The first factorial accounts for the singleton parts."),
            Theorem("centralizerFactor_finPartition", "The factor is invariant under reindexing",
                "For any permutation g of Fin n, centralizerFactor applied to finPartition g equals "
                + "centralizerFactor applied to g.partition."),
            Theorem("nat_card_centralizer_eq_centralizerFactor", "The order of the permutation centralizer",
                "For a permutation g of a Fintype α with DecidableEq, Nat.card of the subgroup "
                + "Subgroup.centralizer {g} in Equiv.Perm α equals centralizerFactor g.partition. "
                + "Filtering out singleton parts recovers g.cycleType, so Equiv.Perm.nat_card_centralizer "
                + "gives the stated factor."),
            Definition("partitionFiber", "The permutations realizing one full partition",
                "For p in Nat.Partition n, this finset filters the universal finset of Equiv.Perm (Fin n) "
                + "to the permutations g with finPartition g = p."),
            Theorem("card_partitionFiber_mul_centralizerFactor", "The fiber size times the centralizer factor is n factorial",
                "For every p in Nat.Partition n, (partitionFiber p).card times centralizerFactor p "
                + "equals n.factorial in ℕ. The nontrivial parts determine the full partition at fixed n, "
                + "so Equiv.Perm.card_of_cycleType_mul_eq counts exactly this fiber."),
            Theorem("finPartition_surjective", "Every partition is realized on Fin n",
                "For every natural n, finPartition from Equiv.Perm (Fin n) to Nat.Partition n is surjective. "
                + "The nontrivial parts have sum at most n and sizes at least two. "
                + "Equiv.Perm.exists_with_cycleType_iff realizes those parts, and the unused points give the "
                + "prescribed singleton parts."),
            Theorem("gcdPowerPartition_finPartition", "The partition operation computes positive powers",
                "For a permutation g of Fin n and a positive natural d, gcdPowerPartition (finPartition g) d "
                + "equals finPartition (gᵈ) as a Nat.Partition n. The equality follows from the full "
                + "multiset identity for parts."))));

    private static DocumentBlock.Describe Definition(string declaration, string title, string text) =>
        DescribeDeclaration(declaration, title, text, DescribeRole.Definition);

    private static DocumentBlock.Describe Theorem(string declaration, string title, string text) =>
        DescribeDeclaration(declaration, title, text, DescribeRole.Theorem);

    private static DocumentBlock.Describe DescribeDeclaration(
        string declaration, string title, string text, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            role);
}
