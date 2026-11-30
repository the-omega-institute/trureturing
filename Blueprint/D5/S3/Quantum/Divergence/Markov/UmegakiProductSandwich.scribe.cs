using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.Markov;

internal sealed class UmegakiProductSandwichDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common product sandwich controls the Umegaki relative-entropy defects of physical partial traces.",
        H("Physical relative-entropy tensorization"), Blocks(
            Describe.Lean(DescribeId.Create("relative-entropy-tensorization"),
                DeclarationHandle.Create("D5/S3/Quantum/Divergence/Markov/UmegakiProductSandwich.relativeEntropy_tensorization"),
                H("The common product sandwich inequality"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Divergence/hayashizhao2026doublemarkov")),
                Blocks(
                    Paragraph(Text("Let S = s_R ⊗ s_B ⊗ s_C be a product of positive definite trace-one matrices. "
                        + "Let P and Q have trace one and satisfy mS ≤ P ≤ MS and mS ≤ Q ≤ MS in positive semidefinite order with the same S, m and M, where 0 < m ≤ M. "
                        + "For E equal to B, C or BC, the defect Δ_E is D(P‖Q) minus D(Tr_E P‖Tr_E Q), using the matrix trace-log formula with natural logarithms. "
                        + "These are ordinary partial traces over the indicated physical factors, leaving RC, RB and R, respectively. "
                        + "The theorem proves Δ_BC ≤ ((M + m)/(2m))(Δ_B + Δ_C), independently of the three dimensions.")),
                    Paragraph(Text("The joint sandwich holds along the line from Q to P. The arithmetic inverse forms express the partial-trace defects as squared distances to spaces of lifted observables. "
                        + "The projections for B and C commute at S. Comparing the metrics on the quotient by their common range bounds the cosine between the two subspaces by (M − m)/(M + m). "
                        + "Integrating the inverse forms and then the weighted entropy Hessian along the line gives the displayed upper bound.")),
                    Paragraph(Text("Analytically, the coefficient is optimal for 0 < m < 1 < M. In the symmetric case m = 1 − ε and M = 1 + ε, take the uniform product reference on three binary factors, "
                        + "Q(a,b,c) = (1 + rbc)/8 and P(a,b,c) = Q(a,b,c)(1 + at(b + c)), with signs a,b,c and 0 ≤ r < ε. "
                        + "The strict margin permits small positive t. The ratio Δ_BC/(Δ_B + Δ_C) tends to 1/(1 − r) as t tends to zero, and r can approach ε. "
                        + "For general interior bounds, put the same conditional tilt in a rare R sector of a product reference, choosing the two values of Q/S there near m and M. "
                        + "Adjust Q/S to a constant near one in the other sector and keep P = Q there. Taking the tilt to zero first and then sending the two values to the endpoints gives (M + m)/(2m). "
                        + "If m or M equals one, trace equality forces P = Q = S and every defect vanishes.")),
                    Paragraph(Text("Hayashi and Zhao's Section V asks about an approximate counterpart to exact double Markov sufficiency. "
                        + "This estimate controls the entropy defects on the original factors under the common joint sandwich. "
                        + "How small conditional mutual informations control changes in the common sufficient algebra and its realizations on the specified regions remains open."))),
                DescribeRole.Theorem))));
}
