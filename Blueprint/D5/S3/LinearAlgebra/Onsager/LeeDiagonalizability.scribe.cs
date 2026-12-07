using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Onsager;

internal sealed class LeeDiagonalizabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "All four families in Lee's Problem 11.1 act diagonalizably at every index.",
        H("Diagonalizability of Lee's four Onsager families"),
        Blocks(
            Describe.Lean(DescribeId.Create("lee-onsager-diagonalizability"),
                DeclarationHandle.Create(
                    "D5/S3/LinearAlgebra/Onsager/LeeDiagonalizability.source_families_act_diagonalizably"),
                H("All four Onsager families act diagonalizably"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/LieTheory/lee2026attractive")),
                Blocks(
                    Paragraph(Text("Let V be a nonzero finite-dimensional irreducible Onsager module "
                        + "over an algebraically closed field of characteristic zero. For every natural "
                        + "k, the eigenspaces of each of A_k, B_k, ψ_(k+1) and its tilde partner span V.")),
                    Paragraph(Text("The Lean statement takes modules over the generated Laurent "
                        + "matrix Lie algebra in (27). The paper's injective map from its presented "
                        + "algebra identifies it with this generated algebra. The four matrices in "
                        + "the conclusion are the images in Lemma 4.1, and Lean checks the "
                        + "identities from the recursions (11)–(14).")),
                    Paragraph(Text("Reduce the three polynomial coefficients modulo a monic "
                        + "annihilator. Simultaneous evaluation at distinct regular roots is surjective. "
                        + "Two derived steps kill the exceptional fibers at plus and minus one. "
                        + "Coefficients then vanish at every root, so they lie in the nilradical even "
                        + "when roots repeat. Brackets multiply coefficient ideals, and the "
                        + "nilpotence of the nilradical makes the kernel solvable.")),
                    Paragraph(Text("Lie's theorem and irreducibility make that kernel act by "
                        + "scalars. Subtracting the trace divided by the dimension makes the action "
                        + "descend to the regular quotient. There each family has semisimple adjoint "
                        + "action. Adjoint eigenvectors shift the eigenspaces of the module action, "
                        + "so their span is an invariant nonzero subspace. It equals V."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lee-2026-onsager-diagonalizability"), ResolutionKind.Proved))),
        []));
}
