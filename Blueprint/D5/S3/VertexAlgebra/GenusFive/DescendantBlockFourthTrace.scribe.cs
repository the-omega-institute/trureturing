using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.GenusFive;

internal sealed class DescendantBlockFourthTraceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth trace of coupled blocks",
        H("Fourth trace of coupled blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("coupled-block-fourth-trace"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/GenusFive/DescendantBlockFourthTrace.trace_fromBlocks_pow_four"),
                H("Fourth trace correction for a scalar-coupled block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over a commutative semiring R, let X and Y be finite index types with decidable equality. "
                        + "Let A be an X-by-X matrix, B an X-by-Y matrix and C a Y-by-X matrix. "
                        + "If AB = aB, CA = aC and CB = zI on Y, form M with block rows (A, B) and (C, dI) for scalars a, d and z in R. "
                        + "Then tr(M⁴) equals tr(A⁴) plus |Y| times the correction Δ(a, d, z) = d⁴ + 4z(a² + ad + d²) + 2z².")),
                    Paragraph(Text("The diagonal blocks of M² are A² + BC and (z + d²)I. "
                        + "The off-diagonal blocks are (a + d)B and (a + d)C. "
                        + "Squaring again reduces the terms involving BC using A²BC = a²BC, (BC)² = zBC "
                        + "and rectangular trace cyclicity, which gives tr(BC) = tr(CB) = z|Y|. "
                        + "The coupling condition matters even over the natural numbers. In size one, "
                        + "A = a = d = z = 0 and B = C = 1 give fourth trace 2, while the proposed formula gives 0.")),
                    Paragraph(Text("For the weight-four rungs of the genus-five cube, with n = 42987519 primary states "
                        + "of weight three, the Ward decomposition pairs the coevaluation line with the double-descendant line. "
                        + "Apply the correction there with |Y| = 1 and (a, d, z) = (24611181/16, 15/16, 225n/256). "
                        + "The antisymmetric mixed copy pairs with the image of the adjoint of the primary bracket, giving "
                        + "|Y| = n and (a, d, z) = (60739/4, −3/2, −45·104725/64). "
                        + "Adding both corrections and the decoupled symmetric contribution n(3/8)⁴ to the primary fourth "
                        + "trace gives 130275406724177229924771819/16, with residue 355 modulo 1319.")),
                    Paragraph(Text("For all weight-three edges, the untwisted cube and the swap-twisted Wagner contractions "
                        + "differ by twice the fourth trace on the alternating subspace. "
                        + "On that subspace, the mixed copy couples to the primary bracket image with |Y| = n "
                        + "and (a, d, z) = (4189/4, −3/4, −3·104725/16). With the remaining eigenvalues "
                        + "41 of multiplicity 8463511703277 and 0, the difference is 1151279983143378503775/8, "
                        + "with residue 928 modulo 1319. "
                        + "These substitutions use the raw sphere sewing conventions and the Ward block decompositions "
                        + "as inputs. The geometric comparison in a common plumbing normalization is a separate problem."))),
                DescribeRole.Theorem))));
}
