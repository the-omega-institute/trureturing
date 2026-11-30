using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ConditionalPencil;

internal sealed class PetzIntegratedConditionalPencilDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integrated entropy loss under right partial trace.",
        H("Integrated entropy loss under right partial trace"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("partial-trace-right-loss-div-sq-eq-integral"),
                DeclarationHandle.Create(Module + ".partialTraceRight_loss_div_sq_eq_integral"),
                H("The physical entropy-loss identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Divergence/frenkel2023integral")),
                Blocks(Paragraph(Text(
                        "Let X and R be positive semidefinite complex matrices on any finite bipartite index "
                        + "space with ker X ⊆ ker R. Write G=R−X, X_t=X+tG for 0<t<1, and P=Tr_E X. Let E and E_ret "
                        + "be the orthogonal projections onto the kernels of X and P. Set Y=(P+E_ret)⊗I and Z=(Tr_E "
                        + "G)⊗I. For v>0 write A_v=L_Y+v R_(X+E), where L and R denote left and right "
                        + "multiplication. Set C_v=L_Z+v R_G and b_v=G−C_v A_v⁻¹X. The physical square is the real "
                        + "Hilbert–Schmidt form of (A_v+tC_v)⁻¹ on b_v. It is absolutely integrable over v>0. Its "
                        + "integral equals the real trace-log loss Re Tr[X_t(log X_t−log X)]−Re Tr[(Tr_E "
                        + "X_t)(log(Tr_E X_t)−log P)], divided by t². The fixed joint and retained supports permit "
                        + "singular references. The integrated linear coefficient vanishes by nonnegativity of the "
                        + "loss in the two feasible directions through X."))),
                DescribeRole.Theorem))));
}
