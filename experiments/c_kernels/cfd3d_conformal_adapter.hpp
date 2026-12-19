#pragma once
/*
 * cfd3d_conformal_adapter.hpp ? ?????????? ????????????????? C99-????
 * (NavierStokesMathlib / Lean 4) ? MAC-????? ??????? cfd3d (UvwCpp.cpp).
 */
#include <cmath>
#include <algorithm>
#include "Defines.hpp"

namespace sintiez {

constexpr Real NS_KAPPA_DEFAULT     = Real(1.0e-3);
constexpr Real NS_OMEGA0_SQ_DEFAULT = Real(1.0);
constexpr Real NS_DT_CERTIFIED      = Real(9.5047774601e-03);

inline Real conformalPhiSq(Real omega_sq, Real kappa = NS_KAPPA_DEFAULT, Real omega0_sq = NS_OMEGA0_SQ_DEFAULT) {
    if (omega_sq <= Real(0.0) || kappa <= Real(0.0)) {
        return Real(1.0);
    }
    return Real(1.0) + kappa * omega_sq * std::log1p(omega_sq / omega0_sq);
}

/* ?????????? |omega|^2 = |curl(U, V, W)|^2 ? ?????? (i, j, k) MAC-????? cfd3d */
inline Real cellVorticitySqMac(
        int i, int j, int k, Real dx, Real dy, Real dz,
        const Real *U, const Real *V, const Real *W) {
    const Real dw_dy = (W[IDXW(i, j + 1, k)] - W[IDXW(i, j - 1, k)]) / (Real(2.0) * dy);
    const Real dv_dz = (V[IDXV(i, j, k + 1)] - V[IDXV(i, j, k - 1)]) / (Real(2.0) * dz);
    const Real du_dz = (U[IDXU(i, j, k + 1)] - U[IDXU(i, j, k - 1)]) / (Real(2.0) * dz);
    const Real dw_dx = (W[IDXW(i + 1, j, k)] - W[IDXW(i - 1, j, k)]) / (Real(2.0) * dx);
    const Real dv_dx = (V[IDXV(i + 1, j, k)] - V[IDXV(i - 1, j, k)]) / (Real(2.0) * dx);
    const Real du_dy = (U[IDXU(i, j + 1, k)] - U[IDXU(i, j - 1, k)]) / (Real(2.0) * dy);

    const Real wx = dw_dy - dv_dz;
    const Real wy = du_dz - dw_dx;
    const Real wz = dv_dx - du_dy;
    return wx * wx + wy * wy + wz * wz;
}

/* ????????????????? ???????????? ???? ??????? ??? cfd3d::calculateDtCpp */
inline Real clampCertifiedDt(Real dt_cfd3d, Real phi_sq_max) {
    const Real dt_safe = dt_cfd3d / std::max(Real(1.0), phi_sq_max);
    return std::min(dt_safe, NS_DT_CERTIFIED);
}

} // namespace sintiez
