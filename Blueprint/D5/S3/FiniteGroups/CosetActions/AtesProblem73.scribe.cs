using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CosetActions;

internal sealed class AtesProblem73Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conjugate membership on the other right cosets forces all output displacements into the normal core.",
        H("Ateş, Problem 7.3"),
        Blocks(Describe.Lean(
            DescribeId.Create("problem-7-3"),
            DeclarationHandle.Create("D5/S3/FiniteGroups/CosetActions/AtesProblem73.problem7_3"),
            H("The distinct-right-coset condition implies (H1)"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/ates2026cosetgenerators")),
            Blocks(
                Paragraph(Text("Let H be a subgroup of a group G. The states are the right cosets Ha. "
                    + "Suppose that at each state Ha and input u, the output displacement d = θ(Ha,u)u⁻¹ "
                    + "belongs to b⁻¹Hb for every b with Hb ≠ Ha. Then every displacement belongs to "
                    + "the normal core of H, which is (H1) in Theorem 6.6. At the state H, writing "
                    + "κ(u) = θ(H,u), this gives κ(u) ∈ Hu, the coset-preservation condition "
                    + "in Lemma 4.2(a).")),
                Paragraph(Text("The hypothesis tests all but the conjugate indexed by Ha. "
                    + "If Had = Ha, the right-coset equality gives ada⁻¹ ∈ H. "
                    + "Otherwise b = ad lies in a different right coset, and "
                    + "(ad)d(ad)⁻¹ = ada⁻¹ supplies the missing membership. "
                    + "This gives the full intersection of conjugates. "
                    + "The argument applies to arbitrary subgroups and output maps and uses only "
                    + "the distinct-coset condition of Corollary 6.3."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("ates-2026-coset-preservation-problem-7-3"),
                ResolutionKind.Proved)))));
}
