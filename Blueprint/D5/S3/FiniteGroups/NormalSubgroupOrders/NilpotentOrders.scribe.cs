using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.NormalSubgroupOrders;

internal sealed class NilpotentOrdersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every order admitting a nonnilpotent finite group admits a noncyclic finite group with property D.",
        H("Das Problem 7.1 Sufficiency"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-congruence-of-biprimary"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_congruence_of_biprimary"),
                H("The two-prime Sylow argument"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/pakianathanshankar2000nilpotent")),
                Blocks(Paragraph(Text("A nonnormal Sylow subgroup in a group of order supported on two primes has a Sylow count that is a positive power of the other prime. That count is congruent to one modulo the Sylow prime."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("prime-witness-of-congruence"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.prime_witness_of_congruence"),
                H("The witness at the full order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The least positive residue exponent divides the congruence exponent. Euclidean division of the full p-valuation by the least exponent gives k and r. Removing both prime powers leaves an unrestricted coprime factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pakianathan-shankar-bridge"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.pakianathan_shankar_bridge"),
                H("The nilpotent-number implication"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/pakianathanshankar2000nilpotent")),
                Blocks(Paragraph(Text("Pakianathan and Shankar use the biprimary conclusion of Schmidt’s theorem on a minimal counterexample. Here induction makes both proper subgroups and smaller quotients nilpotent. A proper nontrivial normal subgroup gives a normal p-subgroup and then a normal Sylow subgroup. A nonnormal Sylow subgroup at another prime forces the quotient by the normal Sylow subgroup to have prime-power order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("das-problem-7-1-sufficiency"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/NormalSubgroupOrders/NilpotentOrders.das_problem_7_1_sufficiency"),
                H("Sufficiency for every positive order"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("n"), InMacro, Mathbb, Grp(F.Id("N")), Comma, Sp,
                    D(0), Lt, F.Id("n"), Rightarrow,
                    Operatorname, Grp(F.Id("DasAntecedent")), Open, F.Id("n"), Close, Rightarrow,
                    Operatorname, Grp(F.Id("DasConclusion")), Open, F.Id("n"), Close))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/das2026propertyd")),
                Blocks(Paragraph(Text("For any positive n, a finite nonnilpotent group of order n supplies the prime congruence. The construction gives a finite noncyclic group of that same order whose normal subgroups are uniquely determined by their orders."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("das-2026-property-d-sufficiency"), ResolutionKind.Proved)))));
}
