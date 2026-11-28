using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FiniteGroupContrastBoundaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which rational signed contrasts attain the boundary on a finite group?",
        H("The rational contrast boundary on finite groups"),
        Blocks(Describe.Lean(DescribeId.Create("finite-group-contrast-boundary"),
            DeclarationHandle.Create(
                "D5/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary.finite_group_contrast_boundary_iff"),
            H("The five attainable signed boundary pairs"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Fix rational numbers t and d. A finite group admits a symmetric "
                    + "real positive semidefinite kernel K with rational nonnegative entries, "
                    + "unit diagonal, and invariance under simultaneous left and right translation, "
                    + "such that K(1,g) = t and K(1,h) − K(g,h) = d for some g and h. Require "
                    + "K(a,b) < 1 for distinct a and b and require K to attain zero. This "
                    + "realizability together with d² = 1 − t is equivalent to membership in "
                    + "the five pairs (0,−1), (0,1), (3/4,−1/2), (3/4,1/2), and (1,0). "
                    + "The compared points may coincide. For arbitrary reference point x, "
                    + "left translation by its inverse gives g and h from y and z.")),
                Paragraph(Text("The reflected point h⁻¹g swaps the mixed readings. On the boundary, "
                    + "a nonzero contrast forces the reflected overlap to vanish and yields a "
                    + "linear relation between the two differences of Gram vectors. Right "
                    + "translation propagates the relation to the whole span of kernel rows. "
                    + "On an eigenspace for the h-translation this makes the g-translation "
                    + "act by a scalar. The group is finite, so the two eigenvalues u and v "
                    + "are roots of unity. For a positive contrast p/q strictly below one, "
                    + "their relation is q(1 − u) = p(v − u/v), with u ≠ 1.")),
                Paragraph(Text("Coprimality makes (v − u/v)/q a nonzero algebraic integer. Each "
                    + "conjugate has modulus at most 2/q. Its absolute field norm is a "
                    + "positive integer, which forces q at most two. Reflection reverses "
                    + "the sign of d. This argument uses rationality of the contrast and "
                    + "allows real values of K.")),
                Paragraph(Text("For both half-contrasts use the cyclic group of order six with "
                    + "kernel depending on b − a through the values (4,3,1,0,1,3)/4. The "
                    + "Gram form is a nonnegative sum of three rank-one forms. With "
                    + "references 0 and 1, probes 2 and 5 give −1/2 and 1/2. The identity "
                    + "matrix on the group of order two realizes the three endpoint pairs."))),
            DescribeRole.Theorem)),
        []));
}
