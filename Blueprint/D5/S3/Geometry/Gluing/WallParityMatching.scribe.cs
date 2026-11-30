using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class WallParityMatchingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parity markings at saturated face counts correspond to shared-wall matchings.",
        H("Face parity and matching saturation"),
        Blocks(
            Paragraph(Text("Each distinct wall has one or two distinct incident cells. Each cell is incident "
                + "to at most three walls and has a single cap. A marking selects sets of walls and caps. "
                + "Every cell has an even total of selected incident faces precisely when its cap bit equals "
                + "the number of selected incident walls modulo two.")),
            Result("wall-parity-defect", "parity_defect", "Double counting the parity defect",
                "Summing marked wall incidences over cells counts an exposed wall once and a shared wall "
                + "twice. At cell degrees zero through three, the degree equals its cap bit plus twice the "
                + "indicator of degree at least two. Comparing the sums gives the defect formula."),
            Result("wall-parity-saturation", "even_saturated_iff", "Saturated markings are matchings",
                "Saturation makes both nonnegative defect terms vanish. Every marked wall is shared and "
                + "at most one marked wall meets each cell. Conversely such a matching, with one marked cap "
                + "at each covered cell, satisfies parity and saturation."),
            Result("wall-area-extracts-quotas", "area_eq_iff_sameQuotas", "Recovering quotas from area",
                "Summing the actual area once per marked face groups into a sum of type areas with natural "
                + "multiplicities. Rational linear independence makes the coefficients unique, including "
                + "when some types have multiplicity zero."),
            Result("wall-area-matching", "areaMatchingEquiv", "From an exact-area query to a matching",
                "The reference marking specifies the type quotas, with cap count equal to twice its wall count. Parity is "
                + "required only of witnesses. Their wall sets and the matching quota fiber are in bijection.",
                DescribeRole.Definition),
            Paragraph(Text("For a disk built from triangular cells these statements give the finite interface "
                + "used in the reduction. The spherical realization must supply the incidence data and "
                + "prove rational independence of the realized type areas. The path gadgets and their "
                + "size and bit-complexity estimates also require separate proofs."))));

    private static DocumentBlock Result(string id, string name, string title, string argument,
        DescribeRole role = DescribeRole.Theorem) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Geometry/Gluing/WallParityMatching." + name),
            H(title), StatementSource.FromLean(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(argument))), role);
}
