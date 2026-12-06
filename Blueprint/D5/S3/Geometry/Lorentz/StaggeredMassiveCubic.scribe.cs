using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class StaggeredMassiveCubicDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two equal positive-mass staggered scalar legs and a nonzero massless output have no cubic frequency resonance at strict CFL.",
        H("Equal-mass staggered cubic nonresonance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("strict-equal-mass-staggered-nonresonance"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/StaggeredMassiveCubic.strict_equal_mass_staggered_nonresonance"),
                H("Equal-mass staggered scalar phases at strict CFL"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In three spatial dimensions choose strictly positive weights and a positive scalar mass square whose sum with all the weights is less than one. Take the two scalar momenta at p and k minus p and the massless output at k. Require a nonzero half-angle sine in some output coordinate.")),
                    Paragraph(Text("All three time-step phases lie strictly between zero and pi. Every signed sum avoids every integer multiple of a full turn. The argument represents the three cosines by a Gram matrix with a common nonzero coordinate and an opposite mass coordinate for the middle vector.")),
                    Paragraph(Text("The live Gram determinant is positive. A signed resonance would make it vanish through the cosine addition law."))),
                DescribeRole.Theorem)
        ), []));
}
